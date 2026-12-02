import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128757__k11_aux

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
def goal_23 : Nat := 0x2323000023230000232300002323000023230000232300002323000023230000
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0xfafa0000fafa0000fafa0000fafa0000fafa0000fafa0000fafa0000fafa000
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x323200003232000032320000323200003232000032320000323200003232000
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xa800a80020002000a800a80020002000a800a80020002000a800a80020002000
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xabab000023230000abab000023230000abab000023230000abab000023230000
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xbbbb880033330000bbbb880033330000bbbb880033330000bbbb880033330000
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xafafa0000fafa000afafa0000fafa000afafa0000fafa000afafa0000fafa000
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xababa80003232000ababa80003232000ababa80003232000ababa80003232000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_23
def pairsG : List (Nat × Nat) := [(0, 16), (1, 17), (5, 21), (18, 16), (20, 16), (19, 17), (20, 21), (23, 21)]
def r1sG : List Nat := [0, 1, 5, 18, 20, 19, 20, 23]
def r2sG : List Nat := [16, 17, 21, 16, 16, 17, 21, 21]
def mpG : Nat := 0xff
def pool6G : List Nat := [25387938615312]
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
  | 0, 0 => 0xf8d4a8a6
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc400e6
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

namespace S_29
def pairsG : List (Nat × Nat) := [(0, 16), (1, 17), (5, 13), (5, 21), (8, 24), (9, 13), (9, 25), (12, 13), (29, 13), (20, 16), (20, 21), (29, 21), (28, 24), (29, 25)]
def r1sG : List Nat := [0, 1, 5, 5, 8, 9, 9, 12, 29, 20, 20, 29, 28, 29]
def r2sG : List Nat := [16, 17, 13, 21, 24, 13, 25, 13, 13, 16, 21, 21, 24, 25]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [32010878849040]
def xsM : List Nat := roots_29.map (· &&& dom_29)
def goalM : Nat := goal_29 &&& dom_29
def NN : Nat → Nat
  | 3 => 4
  | 4 => 58
  | 5 => 24
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb816047b7d794f7534c9569d2c7b0520
  | 4, 0 => 0xfdb62c9ff3c15aeff0d483aceda2b1e5ecbbbbbeec73bb34e8a74740e2ea7789e2b40b1fe20582c4e14b216be0a0c8cedc9a0b92da8a0e89d9eee153d7bc89c9d7564fbbcf56aaa5c2bd6baebcdc72bab5efa0dab293a696b25d3a2cade290bdaa5271b9a9981060a89ed4e6a5fc9022a577411ca4e6fa87a2c3109a9fa33eb09699e0868a321c1e867ac357865805667a4535ac74638ea0740b95c57184a9af6c950e636b0fff8f66430f93655230a262a03cb3618f55705931185157a08a915478f6c74ea4f45b4665fc054658d506378d27972d9855e72d78590c1fed7986159ce3aa11a1f25e
  | 5, 0 => 0xe14b216bdf04d5e2dc9a0b92d7564fbba2c3109aa05e836f9d29867a9655067c95e373678ff037468c6034cc872b0d7a865805667f3a6b5974bc40266b7d44eb68219fae64e0fdab57a08a914ea4f45b43d60cad2e4aa4b611a1f25e0a23838c
  | 6, 0 => 0x86580566
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c101010104444444700030008c8c8c8f3330000c040c0422222222
  | 0, 1 => 0x8080808003300338888808030303030000cccf3332222cc00cc022220000
  | 0, 2 => 0x800080033223322c0c0000222022204c4c4c4f3113311880088030302020
  | 0, 3 => 0xccc0ccc0220022cc0ccc0f232323200c000c33003000cc88888b3002200
  | 0, 4 => 0x888888033333300cc0000033333030ccc0ccc11331133c800c8030303000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x8418c204530840cc20403
  | 4, 0, 0 => 0x8954f40891c6408710540891d440891d3424700b40921c0408900c4087211408940040873ce408714e40891cd424030b42891c840871004
  | 4, 0, 1 => 0x24714b408701b40921c5408030e4087011408914c4095100409a1c0409924740891c040981c0408701741c044b40961d1408710f408044c4
  | 4, 0, 2 => 0x891cf4087022408700e40a11c0408400c408980040891c540873d7408701f408701e409d00c42473cb408970f41c038b40890cc40893cc4
  | 4, 0, 3 => 0x8744f408744540891e7409d1c049a51c0490954040a310041c400b409c10040891c34
  | 5, 0, 0 => 0xa3247014225c1c050891c0154224700c5002247010a0891c0590224701422651c050891c0394224700b50091c02d0008900c40891d5014224701150021c401025891c05
  | 5, 0, 1 => 0x22473d0224700850021c039000891c540021c045260891c050891c4014224700f5
  | 6, 0, 0 => 0x891c04
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 30 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfe316805a47980a5fff00fe0296e
  | 0, 1 => 0xa43060fa43007303fff6ee7c2900
  | 0, 2 => 0xa4039fefc0296c5bcfff1a583f0c
  | 0, 3 => 0x19fc00ee7cffee1833980e5bb960
  | 0, 4 => 0xa583ff0e403f8cfff169fe783f80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x36b000048441a4ffffe5b0692dee
  | 0, 1 => 0x36b0e0bb7bb2530693fffc7d2c4a
  | 0, 2 => 0x693dfe3022decc94f3f58790dac
  | 0, 3 => 0xf96cc0acfdedee30231f4f7fb1f4
  | 0, 4 => 0xb7bbfffc143ffff7f1e1b8790dac
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 40 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 40 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 40 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 40 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_29 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_29 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_29 goalM u ys) : RunD dom_29 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_29 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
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
private theorem z4_48 : ∀ i, 48 ≤ i → i < 58 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 58 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 24 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 24 → Z 5 i = true := (range_split z5_0 z5_16)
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
  scr dom_29 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_29 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_29 roots_29 goal_29 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_29 goal_29 := by
    have h0 : isConstB dom_29 goal_29 = false := by decide +kernel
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

end S_29

theorem low_29 : Lower dom_29 roots_29 goal_29 7 := S_29.noCircuit

namespace S_31
def pairsG : List (Nat × Nat) := [(0, 16), (1, 17), (5, 13), (5, 21), (8, 24), (9, 13), (9, 25), (12, 13), (15, 13), (29, 13), (18, 16), (20, 16), (19, 17), (20, 21), (23, 21), (29, 21), (26, 24), (28, 24), (27, 25), (29, 25)]
def r1sG : List Nat := [0, 1, 5, 5, 8, 9, 9, 12, 15, 29, 18, 20, 19, 20, 23, 29, 26, 28, 27, 29]
def r2sG : List Nat := [16, 17, 13, 21, 24, 13, 25, 13, 13, 13, 16, 16, 17, 21, 21, 21, 24, 24, 25, 25]
def mpG : Nat := 0xfffff
def pool6G : List Nat := [25387804200208]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 2 => 1
  | 3 => 15
  | 4 => 76
  | 5 => 362
  | 6 => 252
  | 7 => 23
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x1372b885
  | 3, 0 => 0xf718f685dd81e340caf7e286c1f3f9669c2547109ab8f8207683cc1d6899852059e489bf4841995b343b17bf278214e41b01b13709888a1a05b3508a
  | 4, 0 => 0xe2be68b3e0783a2dde42f039d829ca13d4549083d3b4b280cfd7265acf64e01bcc71b891c5a26db8c2b00334bd9642d2b51e1c29b311d55faf3c9bcfadf4c767adeaa102ac232339aafae26ca834c1cea1179a8da0c629caa0a241ca9e00092c9ae2377e99d5e16c9999227f95071325942e403291b4f06b8f21090181b0b02f7ab691b46f267fc66b7d44ab695a381965c6e9d25d0196014f52fd11499aca2b44424365433cff2b3e38ab3c3ca9aa3c3ae782173ad17ec4373ac51934a0ce2132c855f9309cc6222bfb407a2885c9b823fcc6911d22750318bcb4d516e2d9541264a9d4119104290964c278080a0a0806fc658906f76a3605b3508a0263fa2e
  | 4, 1 => 0xff1638fefedf6901fd28a504fb4bc04afa1b616bf82d720ef0c8e11cea1245aee9c24d74e877a8dbe7fa4f4fe4251aca
  | 5, 0 => 0x2d4d6fc62c183f882ab31d7729ed984f28976aff27471bf026b5479226a5cbac2692daf5254b17d7249b183d2317d28822eb719d2289b2351fdd2fa61fb5ca211f66a2d41f3073e81f2e8eac1f23ee641bae10a41b8521741b3333781ae126f51aadba8818b6b8fb18afffba17b1bde2171a6e4016c05c341610ad0d15f3de4414fbbb46137692ce12eb204712e3835e12b86151127d4879114309450fa97ca70f65fcb30eedfef60eb8ff550dd05af90dc4602d0cd9eb350cd400cb0caec5ce0c242f8e0bb4fa020a6fe1860a2c7f8709bda3f208d8769f08beeedb08417fda0378193b027c6fe10273ed54025dc5c70249e17101bc14db0174bb5700ac0315
  | 5, 1 => 0x550d7fce51f992bc51e7c38651e6ab0a51cc3f1051be0d135051f0284fd7d7484faf070a4f62499c4eb24a024e780e394d87b32a4c9edd784c1c55a14c06f15e49def5db49d186d349a89f244957d1ad48fdad4347895471476d8a02475d61fd461d1dc9456836bb45103861446e60fc435fc70c433f097042c7317f42c5acaf428d989c41c8efa741c291853fd770803f73e6823db78b773d0f609e3cf59b803b2730aa3ad17ec4397d1e38395667f3392b0e6a38aa5446378c1b0b37822868373ed04d35a0f1f1353483bc345001ae33752c433311365a3151bcb430da844e309cc622304692ad2fbc1afa2f9a20792eab00632e637db42e54e1552da2906d
  | 5, 2 => 0x83acf4d28309807382ac164c829a6aef81e313a281be166e81b31558816aa0678105cd9080a2cf6e8070fc6a7e8f2c467e3570eb7de578b17ddddbc87dc4bb157cd46ea87b6e01d6797721737913c2bb78ee2b6078775daa783d3d1c779512437735e7c57704b1be76d601c775e58c2f75611ce6747aa7ce7403154e73b0c00f733005eb72fdbff87255ed0b7225db9b719a64316f76205d6f23e7886f1ea2956ed5b3536e4a0d926d3267f56ca149256c1540406a297298688ed7426753f6bc671f8e176606478c623a5b1f602fe77d5ed005655c3c0acc5b7ac67b5b68de395b0f668c598837d35915294658f770b15822550a57eef644577e12ac554f6acd
  | 5, 3 => 0xb3951f37b3522835b216e013b0b0bd70b085b0ceaf3c9bcfaf197a26acc34811ab056deeaa97269ba9e23f8da9b957dea9a4543aa9862d0aa912afb1a8f8042aa80eb280a807a91ba6f4c566a646d908a46ad70ea3fc2a78a3a4acb0a3707fc6a336df34a28e8f6fa1a53fbca1658a2ba09b4a5b9fdbc5ae9fa1397c9efbf0759df7270a9d4727709c9cd2af9c78908d9bef18939bd4dcb89bc5ed9b98f071bf983e66769804701597ff76a097c996329785e30f97821777966691b9966667cf95c0f2b295b6fd7c954bc44b94cd62f893cbb3ed9293e7f791ba5ff191a02416916b85db8e7d26af8e6344938acfdfff85269851842e50c9842d2a0f83bf5c22
  | 5, 4 => 0xdcbeda5cdc94bc9bdb7eba90db22c55fdacfbdf2dacebaf6da15dff7d9344328d8656ea2d844b106d65a8e5dd4e04b0ed4549083d3f9f4f4d3bb75bfd34f66c9d3229a7cd31e3766d201ca2dd1d6e8b9d1053a27cf53149dcee3a273ce5ac64ccde5609bcc7fcc7bcc25d5bbcc1e6727cb031d2ccaef1260c89f8ffcc7ee3bafc7b5204fc795e339c7366336c69db436c66ecfa1c53a5f1dc4f174fec455e448c41e0c58c36bcc95c3493687c2e94eaec246001ac0d10f05c059c654bf94dc29bf2d3a6bbe9dc9b6bdd23469bd01aa94bc3a16ffbb98828bba1b872db9aca26cb93c5655b9147de5b8b385a7b8638d6db7d155a5b5fabc6cb59c7568b5213178
  | 5, 5 => 0xff3ad533ff279f43fd6f0053fd0e8560fccbb1bffbe59572fb565be2fa9c8073fa1b616bf9777f19f82d0715f6f65b19f6cc0b0ff6902fc2f489cb05f424ed0cf3c2a8baf3069da0f0918878f022270def5190e2ef42c677ef32b60cef317dcbec1085feeae840caeaa7fc35e9a4b474e728020ae71f719be6ff3a52e5924ae2e46cd8a6e3527e71e2bccf06e22ffdcae0324422dfa68e42deae46bade7a568fde2a5e55ddf6316b
  | 6, 0 => 0x46261df4461d1dc945c9136044686d6243932059435fc70c433f09704279bd044188c1e53fd137863f4a3df73c94afaa3b1e5a1b3a490d1238dfb90535e85b88359062a93421955a3216e1eb2fe39c9c2effdbd02e71161b2e0794482d3640172cde55712c50a23e2a7c12ed27bebc3025bdec562515df9724daf21d2200a8ef21c6893b20f514d6205f4d0c1e8f77a11e50a10f1e2ba0b81d3eae291ceeb5ef199f39401773a969162a946a151f252714dc97f7142c985d13f25c9413a4a2a813020185105d54730cb5dee50c7dbc4a0adc48aa0ad3a9d80a8a4f0e0974d4bb090f691808417fda079fc0ce0752e6ef07433e02042f0bce02ee6cc501d992f2
  | 6, 1 => 0x8508766b839f2b3c82dce69482ac164c80abcf998033d1dc7f95d5887f5cbff07f162ddf7de578b17ddddbc87d2e058d7b72526d7a9622557a04c1c1778f0ba9776eabe0770f4e3f764585d575ff193a75d4341274cfc06a736c0bfb7308fdf96f367d346e312aad6d5a53076c6f13c16be43cfb6add4a6469f374776972d9fb691e276e6808ddca670b0b7066bb1336656abff2650d8ca2648bc13a6432baff63f4caac62446dd561b03f6d5f84236f5d70ffef5d0a1a1c5c34cd135c2e13b05b4f406c58c267945865448156832b8c556b85ef52e400695171b7b94f6731104e9ea6914e94281c4c6898454c67d2ee4c17dab44aa0e6ac49a89f2449a52f42
  | 6, 2 => 0xc13b0927c110e8e5bf55ea1abc0693bebb6d5d4fbaa62ab4b9aca26cb75e093bb74dab72b6ae09a1b6ad444ab693e446b65d4c10b61e7e95b58372c9b4cbdf3db331484eb0628f25af59c7e4af58523bade2fa2facc34811ac6dc52bac6d0390ab95585aaac2f11ea9e72701a99b710ca973f1b5a8c42078a892e44ea70fd270a3a4acb0a23928b7a18c6593a09b4a5ba096d74e9ee863539eb86ca49e13164a9d7cd1db9d5a4f729d4bf3ff9bd4dcb899c05aac989ce8d797d8addb94c184499432be9493efc79292b47f7091a0241691223d359069c14a8ff455568f9570a78c461a4b8bf7695e8ad78810894af97987cc21bc878831b4863508a885a091e5
  | 6, 3 => 0xffbd0d8effae031bff95238afed8b612fe96cb13fdf2ee4ffb6ff64ffab66673f9818a2df9777f19f93b8d1bf7af5776f62828bdf4e7e3c8f414322bf1e8a254efe60341eea19148ee9983a6ee3af611ed2257f0ec4ef7f4ec16e3e1eba23326eb523aeceaca1ee4ea5995a1e89e8f0de84a84a4e67ee6c5e5c07ab4e5577e01e5514195e4063d6fe2fca8e6e214b9b9e05b7550de666465de2a5e55dc94bc9bdc072e4edadb07f9d8f0e129d8caa672d8344ba8d55cb1a2d523cb02d4876499d36f260fd24e4f26ce52c4facba2ea2cca5afc2cc9b67325c7366336c5375be9c4ba6a74c3f01dcec307d8f0c2e94eae
  | 7, 0 => 0xea902df2e269044ad5d7a2ceceef2316b98e8086b762f0afb41bdfa3aacb8ff0a78f08148fd54a877f26f0c7723d966c62f72036599be9b2569c8b90564c93565051d66b34b0cb8f2c35619121a8620b14e17f6b09e2bbbd090d6eb4
  | 8, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xccccccccf0d0f0d0ffff5050ffff0000f000f000dcdcdcdcffffdcdcfcdcfcdc
  | 0, 1 => 0xf500f500f050f0500000ffff0fff0ffff555f555afaf0000a000a000f050a000
  | 0, 2 => 0x5555aaaaff00ff00aaaa555550505050aa00aa000f0f0f0ff0f0f0f023232323
  | 0, 3 => 0xaf00af00ffffaaaa55555555ff55ff555f5f5f5f5a5a5a5aafafafafff50ff50
  | 0, 4 => 0xf0f00000cccccfcfff55aa00ff000000ccccccffccccddddaaaa0000aaaaaaaa
  | 0, 5 => 0xf050f000ffdcffdcf0f00f0fa0a0a0a050f050f0f5f5f5f500ff00ffff0000ff
  | 0, 6 => 0x55005500f00ff00f0faf0faff0f0a0a0aaafaaafaa55aa55afafaaaa55505550
  | 0, 7 => 0xfa00fa00ff00f000f0f0f00000aa00aa0f0ff0f0a5a5a5a5af0faf0fffff5555
  | 0, 8 => 0x55ff55ffffffff0000550055ff00a000a0a0aaaaff0fff0ff0f0ffff0000f0f0
  | 0, 9 => 0xfafafafaaaa0aaa0aaaaa0a0fafaf0f0fffff0f0fafa0000ff5fff5ffaf0faf0
  | 0, 10 => 0xaaaaa000555500000f0f0000aaaaafafff00aa00aaaaaa00ffffa0a0a0a00000
  | 0, 11 => 0xa0a0a000aa0aaa0a5555ffffffaa00000f0f5f5fffaaffaa00005555aaaaffff
  | 0, 12 => 0xffff0f0faaa0a0a0ff0aff0a05050505fff0ff0000f000f00f0fffffffa0ffa0
  | 0, 13 => 0xf000f00ffa0a0a0fff0fff0000f000f00ff00f0fafaaaaaffaaaaaaf0faf0fa
  | 0, 14 => 0xff005555505000000f0fff05ff05fffff00000a000a00f0f0a0af0f0a000
  | 0, 15 => 0xfffafffaf0a0f0a0fff00000aaaaaaff555f555f0f0f0fff0aaa0aaaff00ffff
  | 1, 0 => 0xf0a0a0a0aaa0aa00f000ff00aa00a0000f0f0f00f0f0f5f5555555ff55555f5f
  | 1, 1 => 0x5fff5ffff000a000aaaaaaa0aa00ff00ff55ff00ff0fff00ffffaa000000aaaa
  | 1, 2 => 0xfa00fa00555555ffaaff00f0f0f0ff00ff00aa55555500ff00ff0fff00ff55
  | 1, 3 => 0xfffffff000ff0000ffffffaaf0f0f0a0000000ffff555555afaaafaa0a0a0a0a
  | 1, 4 => 0xfffffafafaaafaaafff0f0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x1002
  | 3, 0, 0 => 0x403103040f023040e0230103023050e07303020d3040002304020c3040b0230402093070a0930408073040602305030230403023
  | 4, 0, 0 => 0x1e040e074040e071d4041c11024040b07144040e071b40416071a40307190a4040709144040e07094041811024161107174161107154040302144070a13124000403023041103024
  | 4, 0, 1 => 0x41102294070a1f1240116110240307140d42811072040407190c41627262040425110741611020d42411232040416021b4040719094161122214040e072040407140c411070a1f4
  | 4, 0, 2 => 0x40e07134040f07144042f0720404030220416070a2c4042f071d40416111040403021d4040e072c4042e11024040e07144162d0720403070a20404072c2b40307190d404162a024
  | 4, 0, 3 => 0x5181107404110213404071d354050307144040307144041c340740e07200d404030733411070a1340e071d0d40411073240403073140416022c4051611024041611024040307304
  | 4, 0, 4 => 0x434073c41607203b4051c110740416073a40403071940407392c438040e074041603024041602124040720354040e07374043607204
  | 5, 0, 0 => 0x4164a072c5044911071b5044807132c51e110721135041107471d54624072012504110713455041611071b5044411072c5041611074350442071912516410720405043f11072c5040720123c53e1107200d504163d072c5
  | 5, 0, 1 => 0x4160e071d51e160721125420720120d5161107140d5044f3f072c54b2703072050427072c2950407200c12504071913125041c11071350411074e2950411074d135044c03072050416071b1450403072c1254b3e2707205
  | 5, 0, 2 => 0x4b1627072c504160e07205041611075750411071356504030720555041611222050416110754504071d1229504164c072c5051611071d504164f071b54f0307200d50416074d125045311071d50411030752551161107505
  | 5, 0, 3 => 0x4110e071d51e11030721504340720135043e11074d50416072c5550411072c3c5161107215951c11071d0d504110758135044f072c095164f072c0d5041107500950516110720504491107205072013120d504161123205
  | 5, 0, 4 => 0x3f1107200d5163d07200d50411072c0c5041107205e51e1611075d5043e2707205040307191251c1107200d500040e071d4045c1107135041103074d5041607205b5042703071d5462411072c5041107202b55a1107130d5
  | 5, 0, 5 => 0x4630307205030720120d5045a1634075040f11071d50411071d6251611070a205041107191f5040307206150460110713500040e07204041107131b504163d075f5044211071d5161107190d50416112620504110e07205
  | 5, 0, 6 => 0x416072c615110720090d50411072062504110714295041c1107375041611021d50416110766504651107205041107131d51107132c0d50441030720504163d0752504421107205041611074e50416071b12504030720645
  | 5, 0, 7 => 0x40307206c5041641072c5041107206b5046a030720538041c110750416110220504162a0714546243d072050416072c64504072c0912516072c120d5040720471250469160712504340307205046807203c567160720555
  | 5, 0, 8 => 0x416110731504160720715043e11071d50416700720504166a072c51107203c0d504530720125041103071b5044f072c295041634072c504072113125044207206f5046e1611075161107520d504161107305046d03071d5
  | 5, 0, 9 => 0x160719120d504243d0720504110307575462411075251611074d0d50468072029504741107205041107192950407205e12551162707205731627072050403071d145043d07202951107200c0d5041107207251103072c0d5
  | 5, 0, 10 => 0x4b1627074d50427072009516270720755041107135d504161107335044f03071d516070a201250407191f125041811071d5042707132c5040307201455116110721511071d290d50411074e1350411072c4750442071d125
  | 5, 0, 11 => 0x46d03074e504110721095044f0307205044911072c504650720125041107207950516110714504181107205045311072c50407131d12578110720775041611077650442030720504420720125041611071450416074e125
  | 5, 0, 12 => 0x47d0307205041611077c504241107525041107392051e041c11075041611077b5041c0e071d5041c11071d504700720135163407200d5041107522954b27072029504072c1229504072012625041607207a50416072c145
  | 5, 0, 13 => 0x41107091b51611071b0d50403071920504161107815041c0e07205041c1107205042707200c5042703072c504161107805043f11071d5047f030720504117e0713538161107565161107430d504163d071d5041103074e5
  | 5, 0, 14 => 0x411074d295691611070d5043e0720125118507200d51e1107212950416680720504161107195044211072c5041627074d50403071d125041607311250411074d84504163d07205041607208350460110709504168207205
  | 5, 0, 15 => 0x110721130d51e16340721589161107215161107588850416110214500041611024041107131450403072012504161187075041107091d511072c090d50411072c62504071912295041607192c504161107865110720470d5
  | 5, 1, 0 => 0x1e0411073c5041107135051107208c0d50411071d3c5040b11071d5110758130d5072012290d50416072c125041607196f5048b11071d50416030714504160714125041611075f5531107200d5048a11072054b1627071d5
  | 5, 1, 1 => 0x41634072150411072c8f5041107203c504348e07205040b1107205044f072009504340720295041611078d5462411071d54b160720615048b110720504161107525161107190a5044f07132c573270307205046d03072c5
  | 5, 1, 2 => 0x45a0713125040e07201d504161107925043d07201350411030714504073920125041627071b5511627072c5270307200d5043e11072c5041c071d12504911107205049011072050411071d0c50411072c72504421107195
  | 5, 1, 3 => 0x43f0720125041611074d50427072c0951107131d0d51e5311072151627072c0d5410307200d5041648072c5421107200d51611074e0d5041c07201250411071913500040307144041694072050411071b29504110720935
  | 5, 1, 4 => 0x1e5c16110750411072097504161107965049511071351641072c0d5044f07200c516071d120d589110721135044f03072c5041107214750418110714511072c290d5110720620d504160307195041607191250442072c125
  | 5, 1, 5 => 0x4b110721135241107209b504110307195049a16110756d0307200d504110752135043d030720504071f201254b270720135048a072012504072009125041634071d50453110721504160799125041607199850407132c125
  | 5, 1, 6 => 0x44a030720504169c07205041607521251103071d0d51607190a125041c11072c504533407205041c11071450004030719404163407205
  | 6, 0, 0 => 0x469161107504162407201261e0411030720604601611072c646041611072c6041611072c1b604110307201d604160720122960416117e0720600041611071b54b041611072c6041611072059600110307200d59d0416110720604161107211361e045a1611076
  | 6, 0, 1 => 0x411072012296000453110720504161107201460004110721135161107200d8860478161107206041627030720604162707201261e041611072c6041611072c1d6041611071d14604110720299e6000411072c095001611072c0d500041107204750411270720136
  | 6, 0, 2 => 0x411270307206041c1107201d604164f07202c60416110720506041611072c29604110720290d60416110720626046d1611074e616110758200d64604163d0720604161107131d604421611072069f04161107206000407201229516110720210d604164f11071d6
  | 6, 0, 3 => 0x41611071920600041107131d500041627072c5045a160720126046d160720126000442110720500041611074e504161127072c6047f16110720646161107200d6047d1611072064b161107200d6045a110720136046d110720136000427030720504162411072c6
  | 6, 0, 4 => 0x411072021296041611071d0d604951611072065104161107206730416110720604110720132c66704161107206000416071d12546041611075261e161107200d6161107201d0d604161103071d6041611071d126000411072c295000411072062504161107209e6
  | 6, 0, 5 => 0x46d1611072c600041103071d504164f030720604164f072012604161107205264b041611074d6041611071d376041611072098616110720290d60442160720126041611072075600046d0307205044f110720136045a110307206046d110307206041607202c126
  | 6, 0, 6 => 0x16112707200d604110720293c64604110720296041c1611071d6041648110720604110307202c6161107200d4064b0411072029604160720131264b0416270720638041611071d600043e110720504160720126f616241107200d6045a1611072c64b16110720216
  | 6, 0, 7 => 0x1e0411072029616411107200d6041107201d29600044f03072050416071920126041c16110720600110720290d5044f11030720604161107204d60004420720125000416110714546042411072061e16110720216044211072012604161107204563804161107206
  | 6, 0, 8 => 0x4110720130d61e04163407206890416110720600041c11071d504160307201260416110720566041611072c5060004164f072c504164f11072c66704160720126000407201312504161107208861e041611072160411072013126041611071d56604161107211d6
  | 6, 0, 9 => 0x416110719500043f1107205045c1611072060004163d0720546041611071d65a161107200d604160720129866d161107200d604160720120d64b041611071d60416113d0720600041c110720504a016110720600045a1107135041611075820604161107132c6
  | 6, 0, 10 => 0x78161107200d600041107132c51e041611071d6044f3f1107206041127072029600040307201250416a11107206046016110720604161107203c604161107201b6001611071d0d5161107200d776041103072012604164a110720673041103072060448110720136
  | 6, 0, 11 => 0x164f1107200d60411072021136004b1627072054b161127072061e04531107206a204161107206000416072c125041107202c09604164c1107206161107202c0d604161103072c651041611072c6041611072c12604110307200d604691611072060004110720095
  | 6, 0, 12 => 0x4161127071d6045a11072029600041107200c5046d11072029604161107209b600041103072c5004624110720504162411071d6041607202112616110720130d600041107203c50416110720556041611071d2968904110720136041611072c0d60004161107525
  | 6, 0, 13 => 0x4162707202c6041611072061604161107204e600110720130d5460416072012604162a11071d604110307202164b04160720126000411071d2950416110720406000416071912500041611074d546041107201360416110719126001e1611072154b04110720136
  | 6, 0, 14 => 0x4161134072064b043e11072061e04160720126041607201d12604161107212c600160720120d5041641110720604162a1107206041107202c2960416110720646046316110720616110307200d616110720120d61e0411072013604161107205d604110720131d6
  | 6, 0, 15 => 0x416072012556045a1611071d604a1110307206046d1611071d604161107206c6460411030720604166a11072064b0411030720604110720296260004163407205041611072c096044f110720296
  | 7, 0, 0 => 0x46041611072064b04161107206041611072021600041611072c5000411030720504161107200d60004160720125041611030720604161107201260004110720135041611072013604164f110720604161107202c600041611071d5045a161107206046d161107206
  | 7, 0, 1 => 0x41107202950416112707206041624110720604161107202961e0416110720604161107201d600161107200d5
  | 8, 0, 0 => 0x4161107205
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 20
  | 3 => 28
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 52
  | 8 => 44
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x55500aeb80ffe80ffe00a838077d80fff80fff80
  | 0, 1 => 0xb8390aab80001ff57c7fbaf91dd60088300aab00
  | 0, 2 => 0x32d6ef83f0cd29122880c836051473aeb8c8827f
  | 0, 3 => 0xd8370fff6e32c91faff173cf3638e2dd77ffabf0
  | 0, 4 => 0xaea0055573faf60f82005550f55591cd200cd36e
  | 0, 5 => 0xaab80ffff0aea738c30c2688cbef9d07c0ff820f
  | 0, 6 => 0x30090a97835547faeb0ccd76fcaf61dd76e32890
  | 0, 7 => 0xe83e0f8380aeb800500e5158c9c71dd9773ffe91
  | 0, 8 => 0x37c9fffff002c01f83008c36ef97f3aebff0018c
  | 0, 9 => 0xefbeecc36ccd30cefb8cfff8cefa00fbff3eebec
  | 0, 10 => 0xcd30032c0051400cd37ff8360cd360fff0c8c200
  | 0, 11 => 0x8c300c936232dfffd200514f3fd3fe00091cd3ff
  | 0, 12 => 0xffe73cc30cf93f210411febf00680c515fffc3fc
  | 0, 13 => 0x50070fc30cfebfc0140307c0cefb6efd36eafb8e
  | 0, 14 => 0x1f032c8000073f87f1fff800400c51462aeb00
  | 0, 15 => 0xffbfeac38cfea00cd36f33c935147f4506ef83ff
  | 1, 0 => 0xac30ccc360a83f0c830051470aeb9d32c9f32cf3
  | 1, 1 => 0x77cffa8300cd36cc83f0faff0f97f0fff600016e
  | 1, 2 => 0x780e02c91fd3f0aeb8f07c0e32c90f83f3f83f1
  | 1, 3 => 0xffffc07c00ffffeaeb8c0000ffae91dd37e41062
  | 1, 4 => 0xfffeeed3eefeb8c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3a4ffc5bffc5b003a400000ffc5b003a4
  | 0, 1 => 0x303b4003a4003a4ffc5b30fb5ffc5b003a4003a4
  | 0, 2 => 0x30fb5f03f4cf04a00000c03e4f1c530e3acfffff
  | 0, 3 => 0xf03f4fffff30c11f0ff5f1c53c1042ffffff03f4
  | 0, 4 => 0xe00800000f0ff5f00500000000000cf04acf3ee
  | 0, 5 => 0x3a4f03f40e0080e3ac0e0083efbd0fc0bf0050
  | 0, 6 => 0x3001001fa7ffc5b0e3accffefc0fe5fffff30010
  | 0, 7 => 0xc03e4f03f40e3ac0f00af1ff73efbdf1ff7ffc5b
  | 0, 8 => 0x3fc1bfffff00c01f03f40e3acf1ff70e3ac003a4
  | 0, 9 => 0xcf3eece3eccf3eecf3eefffffcf04af1ff7ce3ec
  | 0, 10 => 0xcf3ee30c11f1c53cf3eef03f4cf3eefffff0e008
  | 0, 11 => 0xe3acc13e630fb5ff05af1c53ff3fe00000cf3ee
  | 0, 12 => 0xffc5bce3ecf13f630c11fe3fc0e008f1ff7fe3fc
  | 0, 13 => 0xf0050fe3fcfe3fc01c030fc0bcf3eeff3fe0f3ae
  | 0, 14 => 0x3a430c1100000f0ff5fffff0e008f1c530e3ac
  | 0, 15 => 0xff3fe0e3acfe058cf3ee31c13f1c53cf04af03f4
  | 1, 0 => 0xe3acce3ec003a4c03e4f1c530e3ac30c1130c11
  | 1, 1 => 0xffc5b003a4cf3eec03e4f0ff5f1ff7fffff003a4
  | 1, 2 => 0xf00a00c01ff3fe0e3ac0fc0b30c11f03f4f03f4
  | 1, 3 => 0xfffff0fc0bfffff0e3ac00000f0c51ff3fec1042
  | 1, 4 => 0xfffffcf3eefe3fc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 20 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 20 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 163 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 163 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 163 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 163 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 18
  | 5 => 349
  | 6 => 262
  | 7 => 15
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfe22b0a8f29f7398f25d37f8ea02b809e65d685bdc28afb9d85bdfc0ae6f5f02a43aa660a2b21dd78693d17d6db941a95fdb2882507fa64a47f270c1464aeda82abf33db0fc988f1
  | 5, 0 => 0x3119d0ba304e77492e09d6412d4a82aa2be527312a8abf7d2a589ab729a0841a290b5fb428cc8cd328b0290b2869bf7b2856841225fb20b42569bf0d254918ad24006f6323c1220e2150aa9120f514d620e61dbb2061284f1f2744bc1f16380d1defa7601dd4c7581dbbc0c31d85073f1c4d355f1b8e99f61a1517b317ac2d6f175774c417428cee16cf12af15d708f514e17f6b14e0de4e14dc97f714392a99141f80e313f25c941302018512f8b5ef12e0d6211141317210b8ac250fd2868e0f99d7b00f72bcf60f63db040f25a69f0ed9319e0d22bc220c3ac9150b4a8d3f0b183cd3053e045403bef123033350e50317b1020232a61e008e31f600417932
  | 5, 1 => 0x60b96fad604f0e325fb4af4d5f56c6aa5d4a37785c3d6f005bde0d5c5bcb454f5b8df9dd5b773ae6599be9b2590dee9258f55e3f58ed30f6581754a75473793554384cd053f9558e53ee0fc5530590bb52963c6a51c83e9350a6630e5051d66b50329cd94e8de08b4dd0e7324c8ec1674c3b691c4a5a78794a0c292249d55d0648c1ab4048795b6a478f8b3b45ec2f6445ace20f4539d1d2443d9fe342ec4d2342b8fb4241f0a538408df2963f2f48233e6be6ba3e66ac913ce708423c7d18fa3b27f2453ad443743ac4071d3a8e0deb3a63e4013a4f857439a239dc380c9fde3793490736a33c5c36872eec364724a53643b33a35191c62343d9f2732f3ca58
  | 5, 2 => 0x8f74f4a08f2219c58e8499918c4efcb68c49f5828c29befa89ebadcc88c0f0ca887a783587ca789b87b6728a87903cd2878b2b4686c11ac186b36589869fe1c384a20bbe847e490383c417e6835faf1382c5d60e82a52fae821d3b4782137bb67f35f7797f26f0c77ea593707db705507cd6ad037bdf60187b7de2717ae11e4078f2baf97713f853755b802975324af5731c29c6723d966c717e4bed7144f0a77144997e70d832506e04627f6d155f576cb7678f6c6f13c16c102d076a286d796a0382f4694027426891d0b86877543867e02e3d67852a7f66944abf66295fe46584f0db6556244d65155896643c1ba2638b72ac623f7186611b082460da160d
  | 5, 3 => 0xc19fb5d5c11440b0c0de8676bee25f18bec1a17cbe3ec6eabdff7995bd9e8954bd655d58bd467f62bd2823a4b9bafe07b966f39eb952d436b880ebfbb831667ab7e7503db7a3286bb6fda74ab6dce9aeb64971e1b63bb47ab4cbdf3db41bdfa3b2f36b02b207c403b1d4fc97b1ac8b84b183043eb0ca974eae4b105dac7d9943ac39b21fab467628a7680dc9a74e4b9ca63a8704a543982da3676081a2f9515ba23928b7a085af969ff4f6a59fa1fb179ec1cd479d6c43149c77ace29c28bedd9be6833d9a120fad98d23fa698b3bfd5985a3dd29747402a95debbc4956af1dd9492f5149393a037938c034e9381e765922d57df905f30038faf30698f8e8a09
  | 5, 4 => 0xeb520ab4ead1f288eacebf92ea902df2e854f0d1e850cb0ee7fc76ace7f1abcde7972f71e7647d99e6c9eb73e500698be49f3c22e3e7059de38b75d6e16d04f7e00cf3ffde7bf76add8ca9eddd263518dce48abcdbc3bd49dbb21419dba6be08db52a451d96d9faad9652b0ad92c4335d9258961d8977634d6ae7082d699dac9d6559e63d523cb02d3e09163d32203add2f2d883d1ac53b3cfbd835ccf5ac9f2ce6e6905cdf91d87cd411603cc4ae8cdcbfe41decb582841ca7a06c3c9a7cb6ac82d3a24c7ce52e1c7acf479c7a14220c6237eb8c610b6abc6097e28c5bbc78dc52b3730c48378e5c305114ec2b26538c2716f97c26a5805c23e8e72c1c4404a
  | 5, 5 => 0xfeabd778fe75684efe31e2dcfdf00b9dfd16f1a9fb186d94fb07fc06faf7c734f9b4d14ff96073d4f8859acaf7b819edf7888efff6c22e4af649f68af6099cd6f3dd570bf3d885dbf333b5c6f2b0bbb3f242e421f18358eff17bbc06f0370f67edfb7b70ed781b03ecfc55ddec5d9d14ec3c6d2a
  | 6, 0 => 0x3e49a4933756899136f89a4836c6fe85365280ab362339013511189234868e873414ebf132e588bb32d3405c315e8b5630b117c62f9e77af2f7dd14f2ea0c3182e2b57032d2c60c42c4f21532c0e991a2bf9d69a2b2489912b00d0ed2a8fa6f129bbdef9298cf01628ff012d27b9bfe1264e27fc23f203802311a020221681752199f5871f90e3431f16380d1ebb963a1e69702e1e2551cb1c27b8bd1b578f6c1b2ce8521ab175cf1708a92515fb06b414db3e841495c9761463a74f13f52d3d13195c25129dfe450df3a9c50caa1e850b57e29308669b7e0713412c055409fa0550d33f04801f2703732ac503254368019d2ee6003e5578002ac174001d64ce
  | 6, 1 => 0x7bb3048f78b3a66d78a547bc7863ae3377f7b44a7644e5a97529471773571db57151443e712a8d656f92c96d6f4a11386ec079dc6d6ab4c46c4ab3166bfabadc6b17bd386ad94e7569478eab6612c5fe65fffdf165d9036662f7203662c36fa260815a696029e0ea6011f9b35e2e0e305deb9c565ab570fb5aa3dacd58e6f25c58af978457f58c9057647bd956c7e66c564c93565606e48855e50f0855a50e7654cfc16d53b9c923522a38b651c443dd516b5db4515a3ada50ce08e54f65843d4e4c7c6e4bb75dea4ad7f59e4a71bb224a5ef3154975830c47dfadaf45eb01f8441fe1cb43e3189343bf7ce843b058e0428d035441e389173f1826db3e959a68
  | 6, 2 => 0xbc3c7ca5ba91efa4b9e3b15eb9ac9224b982c026b8a18bcab7f6a156b762f0afb53566ecb32f8d75b2b1ba1eb1ec6564b0999e17b066581eb033639baf19960baeb972efadcb392ca86bf23ea84eabcda7b7f99da583720da55e3c6ba306f848a25fa3a0a25ede49a20ee60fa15198b3a1454acba13e0ba49fd341cf9f9ebb499f5f58909d2afa179c142924992ad4619546424994d5184d94580ad7941bf3619398e02492967d7791657f4890b3b74b906417778f5b40ab8d14c11b887f5fa987ebbdf287d829ee87adece68765ed6c86b042d186981ddb859d00c8856553c9850e3b13849006c080731e48804078107e3a9e997d809bfb7cfbddfb7cab4ef2
  | 6, 3 => 0xf85151b8f8172bd0f7eebdabf75a3277f68de2a9f5955851f51ce924f51082ecf3515acdf2c4d105f2c3a399f28583b0f16c2f4cf1063df3f0f4f725f0c47005ef362d54edc02e78ecfb3426ec5232c0eba9b53beb85ca54ea70d81ce9a3dbc4e6a1530fe5db76aae49d4a9ce0ea08dedf6eb873de79b842de17f42adc6c9a6ddba59b63db979d40d97a0b8cd96ae784d8d3f1efd8534a6bd6950074d632fa80d2855e18d21f239cd1cf2b62cf3ca80ccf093724ceef2316ce900a5ecd39c9f0cd111835cce2aacdcbd46e77ca6672bfca3a6bcec9ea7394c9c36c46c9a622f1c885181bc459b9f3c3efb6a9c079b776beb7bba7bdffe925bd3d2f9abce62531
  | 6, 4 => 0xffde325cfe66fc6bfdde5180faa988d3fa9d9133f93d6d4c
  | 7, 0 => 0xe39fa026c3e14ac69dcd98c69a98d019974979bd92b4184b7f5dffb96ad88ac6412d52ea34c45f93258c480e202fbf561f16380d1e29e5df0d59fc0a
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1804010000012210800004200c4000000000000000242010000101320800002001c40000324c8200001220310000090104800000101c40000410c9200000200510000100324800000301c40000420c1200000040510000104304800000000000200204802000010807100000c53108000048804400003040220000082201000008010080000480804000004406200420a00118051091008c0000280044001121006300
  | 1 => 0x18a4210000108314800006890840000304402000010801100000c5018800006488040000008062000010a42100000c12108000062900400001000a200000a00510000080008800006490840000310402000020042900000c1300800006080c40000210402000019203100000c12008000062108400000180a2000019240100000800388000068880400001000620000024401000010031480000628044000020006200
  | 2 => 0x104400000008020000000c810000000408800000021440000001922000000006100000006288000000210400000010020000000c11000000062080000003004000000004200000000a1000000007080000c90088000062814400003040a2000019205100000c50388000068900400003040e2000019207100000c5100800000501c4000010484200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x60c102060810004001020608080
  | 5, 0 => 0x1210b962a34294183469324348901e2458e1a2460b14244070c10284
  | 5, 1 => 0x4c152a40c14da34434d053858aa10c80f8d3c7421c3668b153238c0d
  | 5, 2 => 0x3cb47ac3a386ab26606aa244d4871a4d40d22353a6304091c3268f8a
  | 5, 3 => 0x6ad11b30c347b262c08974cbd12e303c28b4810f2644a562e0878698
  | 5, 4 => 0x1a119375c2dc0a3ea1e0e2035d8d74346b9603520d46bdc176e45b26
  | 5, 5 => 0x465cd0d5070a0d0a660a3221201a5234daf16fdf0e5865c3b7c6de8b
  | 5, 6 => 0x24dc689381c6c41a8008d2f0c804027d92880ec6b3205c0b33e14cc2
  | 5, 7 => 0x64644975ed143e8acc4b260106be2c60baf28346c11255a071274629
  | 5, 8 => 0x58363b70e50524807068d2b0429714b8e37681a0046719c143a34685
  | 5, 9 => 0x18794c11ce163e12360921835d8a7c3501b269173b212068d2a48220
  | 5, 10 => 0x22412868d82ba49c0275834230078509058222e046964c88a0d
  | 6, 0 => 0xb15ce56ab50e4da73294da2365cd3870e0d9c7068da13e74d99306cb
  | 6, 1 => 0x39666d2993281c9b3658dab2ce599f425d9af5a6cda8346cbab6698d
  | 6, 2 => 0xa870e51a93ebd7ad406cca3606d1b47264ca362a0d9a36cd9996ac51
  | 6, 3 => 0xa94a5d4b54a6d2a55ad541b66954963664ca2725cca436a4c9f5294b
  | 6, 4 => 0x1b6688db3667d59b3869c9b326cda4369511a36cd7975a8d9b35c6d6
  | 6, 5 => 0x972ea4d1b469cd972c6cea34e8cc974a851b53aa51974aa0d3966d1c
  | 6, 6 => 0xa13a6cd99525cba54aa50a332cd49b5688da5506d3a2728d5394a98d
  | 6, 7 => 0x1b3ec59ab4689ca7646d41b32959a94a58d996294c9b4a60db32e64d
  | 6, 8 => 0x25d4b364e54
  | 7, 0 => 0x70e1c3870e1c3870e1c3870e1c
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_29 roots_29 7 s ws hint
  | 1 => checkCutEntry dom_23 roots_23 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 15 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 15 0 = true)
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
private theorem z4_64 : ∀ i, 64 ≤ i → i < 76 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 12 64 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 76 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 (range_split z4_48 z4_64)))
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
private theorem z5_352 : ∀ i, 352 ≤ i → i < 362 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 352 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 362 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 (range_split z5_96 z5_112)) (range_split z5_128 (range_split z5_144 z5_160)))) (range_split (range_split (range_split z5_176 (range_split z5_192 z5_208)) (range_split z5_224 (range_split z5_240 z5_256))) (range_split (range_split z5_272 (range_split z5_288 z5_304)) (range_split z5_320 (range_split z5_336 z5_352)))))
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
private theorem z6_240 : ∀ i, 240 ≤ i → i < 252 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 240 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 252 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 z6_240))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 23 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 23 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 9 := by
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

theorem low_31 : Lower dom_31 roots_31 goal_31 9 := S_31.noCircuit

namespace S_47
def pairsG : List (Nat × Nat) := [(5, 13), (9, 13), (11, 43), (12, 13), (15, 13), (15, 47), (35, 43), (37, 45), (39, 47), (41, 43), (41, 45), (42, 43), (44, 45), (46, 47)]
def r1sG : List Nat := [5, 9, 11, 12, 15, 15, 35, 37, 39, 41, 41, 42, 44, 46]
def r2sG : List Nat := [13, 13, 43, 13, 13, 47, 43, 45, 47, 43, 45, 43, 45, 47]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [16557351439629]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x4d32ec29
  | 5, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff000000ff00aaaa0000aaaaffff00000000f0f00000f0f0cccc0000ccccaa000000aa00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x3a8c5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf8f87f7ff031b9a5d0636
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffff935bbad93fff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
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
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 6 := by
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

theorem low_47 : Lower dom_47 roots_47 goal_47 6 := S_47.noCircuit

namespace S_55
def pairsG : List (Nat × Nat) := [(0, 16), (1, 17), (5, 21), (18, 16), (20, 16), (19, 17), (19, 51), (20, 21), (23, 21), (23, 55), (32, 48), (33, 49), (35, 51), (37, 53), (39, 55), (50, 48), (52, 48), (50, 51), (52, 53), (54, 55)]
def r1sG : List Nat := [0, 1, 5, 18, 20, 19, 19, 20, 23, 23, 32, 33, 35, 37, 39, 50, 52, 50, 52, 54]
def r2sG : List Nat := [16, 17, 21, 16, 16, 17, 51, 21, 21, 55, 48, 49, 51, 53, 55, 48, 48, 51, 53, 55]
def mpG : Nat := 0xfffff
def pool6G : List Nat := [57274231099413]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 5 => 9
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfc6186b5d9b010ac959f1d2c5ed87399236d2b7b2352f7d623419d7911927a611081c776
  | 6, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfa00fa00fa00faaa00aa00aa00aa33003300330033ff00ff00000000ff000000ff0000f000f000f000f0cc00cc00cc00ccaa000000aa0000
  | 0, 1 => 0x55005500550055cc000000cc0000f0000000f00000fc00fc00fc00fc0f000f000f000f0000ff000000ff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x4321d5432c6543b16543a165431695421685437165432655432105
  | 6, 0, 0 => 0x432165
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xd7bf607b6652c97ffc00f83f8d6394ad36800360
  | 0, 1 => 0xf8499a8368d0390ff3fc29c6b07c07
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe7be6e7be65adbfffe40fffffc6384a5240e7be6
  | 0, 1 => 0x18419a5240c6384e73c439c7b00000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 20 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 20 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 14 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 14 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 14 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 14 then wireAt i else 0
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
  | 5 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xa5e2e6eb8c2a344e27b801ee165cbfdc10d1578a
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_23 roots_23 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 9 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 0 = true)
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
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 7 := by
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

theorem low_55 : Lower dom_55 roots_55 goal_55 7 := S_55.noCircuit

namespace S_59
def pairsG : List (Nat × Nat) := [(0, 16), (1, 17), (8, 24), (9, 25), (11, 43), (18, 16), (19, 17), (19, 51), (26, 24), (27, 25), (27, 59), (32, 48), (33, 49), (35, 43), (35, 51), (40, 56), (41, 43), (41, 57), (42, 43), (50, 48), (50, 51), (58, 56), (58, 59)]
def r1sG : List Nat := [0, 1, 8, 9, 11, 18, 19, 19, 26, 27, 27, 32, 33, 35, 35, 40, 41, 41, 42, 50, 50, 58, 58]
def r2sG : List Nat := [16, 17, 24, 25, 43, 16, 17, 51, 24, 25, 59, 48, 49, 43, 51, 56, 43, 57, 43, 48, 51, 56, 59]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [29803232104464]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xc55bddd0
  | 5, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f00000000a0a0a0a0a0a0a0af0f00000f0f0000f000f000f000f00c0c0c0c0c0c0c0ca0a0a0a00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x568c5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ffc000376daf00fc19e1c73e33f8037000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ffe485776daf5bfdf9e9c72ab248577490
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_59 == dom_59) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 6 := by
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

theorem low_59 : Lower dom_59 roots_59 goal_59 6 := S_59.noCircuit

namespace S_61
def pairsG : List (Nat × Nat) := [(0, 16), (1, 17), (5, 13), (5, 21), (8, 24), (9, 13), (9, 25), (12, 13), (29, 13), (20, 16), (20, 21), (29, 21), (28, 24), (29, 25), (29, 61), (32, 48), (33, 49), (37, 45), (37, 53), (40, 56), (41, 45), (41, 57), (44, 45), (52, 48), (52, 53), (60, 56), (60, 61)]
def r1sG : List Nat := [0, 1, 5, 5, 8, 9, 9, 12, 29, 20, 20, 29, 28, 29, 29, 32, 33, 37, 37, 40, 41, 41, 44, 52, 52, 60, 60]
def r2sG : List Nat := [16, 17, 13, 21, 24, 13, 25, 13, 13, 16, 21, 21, 24, 25, 61, 48, 49, 45, 53, 56, 45, 57, 45, 48, 53, 56, 61]
def mpG : Nat := 0x7ffffff
def pool6G : List Nat := [32010878849040]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 3 => 1
  | 4 => 66
  | 5 => 513
  | 6 => 295
  | 7 => 23
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x8e94851c
  | 4, 0 => 0xf6d61263f63115eef19a1175e98767a4e026ede5dc9c9fbcc9d12a7ec70a273cc444f8cbc21b0912bf7841eabea711f3bd79a324bb3f14c0b9d77bc5b941f9a9b8494210b23e3320af05fbc1ac2d0ea598d673f895068d4d939153e5928ef0fc9089286781aff2a0796025a06f996d706f20ac466d55597a6cb94b26645dad2864041e775b779edb5b1806fb57356860537cb07c533b9fd35052b9da4fe192494e3e81274b45bb2447e85cae46459cd0427aa7b540ecd2903b4c0c6b363cd5943491c2012fcde5602f4ca1ee2dbbf4242c00e2a72b4ed93325f67d671ca1ce671b45cd191a39b815167b1df314d49fcb11fdb90d1122397d0b781e4103248346
  | 4, 1 => 0xff8d0c75f7a2b905
  | 5, 0 => 0x1d3a5bfb1ca8e4481c8540a21b5d4cf81b53de3b1adec27a19e9e42d18bbd66e18a1574217dc1906173ef5b815fffa9415ae25021479853d1435a1ab13ffe503139993571362aaee133433a812fb3b9412d3071512a75a5811defc6011bd896c1175b3f6112719b610c13bed0e47204e0e1f18990e0657900de791320dd7dab00db01a610d77e0280d64d7280c20e32a0b6b2db80b3df5590af6b0080ae466a80aa9e3ee09e3c14e09818a64092ea5f508660e8108558486083c7b0506eb7ff5064683bf062bfc81051f6180050d8bc2047c1ab2046e9c000324834602d59c8a01b28e69017c43e8015338f00122ea90011831a000bab9b9008c8f5c00007bfd
  | 5, 1 => 0x3a43aa863a24ad3d3a0a3d0b39746691396f392d394b790938ac0c1c389edeab384660a9376970983759eaba36fb77fa3592c64e3552d4f9351e4ed63491c2013466969734509ff8342f467e34284301340aea53324fbdff3204584e31344f6330700d142ff9c24a2fb5a0612f3ffb042f349eed2f298d022f1debb22ed2432c2eaa78e82e3fd1472dc5dea12d8e20c52d75a4bc2d2ccf662ca0bc072baa315929861cee2904bfaf28938e01285a2086278802f62646993e260e1191255d7dd4253a32c524c7fbb82395a6c322c67e4d226d9da2220d18e221e2c53d2175b346216aae5121621fbf2011ff711fcf351e1f82dba51f27fcad1e95b1261d787693
  | 5, 2 => 0x555f49d35552437f55070046543e151253abc55753ab9b3b531e2048530d56d6529b985052999e295260287f522f41045204394e51b36901516e14ad50dbf8d05071fa614fdf6c444f08a7674e61a3284ccb013e4c9894ee4b6fc64f4b6f9c334b426b994b2483164aae5a7349b4d228492ad9a648a7358747a73aa547a36d3c47507f3e4646a1be45df630345816c3d4454ecbb4448c7ee440cbd6843383f5243039db1426b12b74228ddd941fba8d2411d431f4111ed4440fdbce53fb6bc293fb019483fab61433f02724b3f00cc063ebcf54f3e73329e3c9d8fd83bea28ae3bb0bb333b35c29d3b1ae6b83aa9af3e3a989feb3a9078393a63ed503a528a44
  | 5, 3 => 0x7f03e6617e4549697d1db9a07cc38ff87cbbffef7c936b097c49b2327c0995e17bf63ebe78f8194e78da92a6781b43ff76a6b9957517cdda74f2449374b1052b74963c39745c2bf8727f2bff712dfbf470fddbb070e15e8a70c217486fb0ef5f6f6675296f4395556f24dc006e0ccd026db29a366cef912e6cab58d76c911c2a6b3550aa6a8c67ad6a326967696cf54b696565426912628c68d008a668b2250868a55f8267298a7e66ad73996634ac316621603a658184216432937d63a8ba70633606f160bf523b60746da460728b375ff5aacb5fdcb7b15d9b48db5d392ae15c8a50585afa07e95a2d5e965971662d58386e9c57f599b855f1909955796df9
  | 5, 4 => 0xa2e39feba1d82355a1c4871fa09d158ba03f2fdfa00a41cca00122a09e9d4b659db7f1b39d6e2d3b9d115e1f9ca3a18f9c03e5ed9bd7e2229ba60e379ac742b69aa1fb479a8df0989a69739a99e8bc5299533a36993f99bd9933217f98d673f898290d28974745c8963194dd94a8c44e93d833db93b13c8792c0884992522e47904e19128fd87eb58f755cde8ec097e88e6c1c748dac6c488d9573d08caa87f38c253c858c2061788c1e74948c0bcea48c05ee208b82024789c6920d896a89b387ba154f872e01f086d9fb9586462e978485e9ff8485b13a845abaf3837ce7ed82bd0fd681aff2a0810934e3800f811b8001f3847fae59ea7f81ee867f22468b
  | 5, 5 => 0xbe12207ebdb61824bd38c873bcbabf19bcaa5343bc532e49bc2eabbabc255142bc20f7bdbbbb9820bac009afbaacb021baa2a331ba7cbbbbb99e8d13b8f7aa6ab8de013eb862b6a0b8157d89b7ffd5ebb7dad59eb79335e5b76e9528b5254638b3883fdab378e8f4b270b119b20a464eb1628e0bb12a3107b0b48baaafc682a6af33ab5eaf0e0d82ae95cdc0ae56697bae53be14adf91e45adf895f4ad6c8295acd19f27acc2de64ac624968abc6046dab7def33ab478e66a9df8752a9a98d54a8ba9da4a7267bc1a71efd5ba6e58fe0a6d20e7aa692e9fca6694127a6597c81a5aa2c43a5875ef1a50cae9ea50a3769a4ea823fa4353d8fa40dbce7a3e36942
  | 5, 6 => 0xdf39cee6defdfa91de9107b9de47d385dddc13acdcbb6dfddc89f24adc1a56dadb7a5cf9db720a32db463241d9563226d8542448d7b95473d6f266e8d6ae2d91d5403d63d49c3c55d42fe509d4063ec3d404dd53d378c9f4d33e5df1d2c9846cd2b01556d29ff184d254eeccd2340250d1bc72e2d197dfc9d168bb2bd10cb2d1d01159c6d000edf0cfc23d03cf854667ce5a6fc8ce0d2594cd37041acc52bfb6cbeccbcccba47410cb3a6d0ccaa7d98cc9a567f0c941c794c8866719c8584c03c7863dfbc72a35a1c4d21118c4a64b39c480cbb4c3c0eb4fc2da4d8cc2cce36ec240d00fc1f7fab9c1775215c124a9eec09a51e7c087182cc0517c91bf0432a7
  | 5, 7 => 0xff50bfabfe59fdd5fc2fbbadfb1eda63fb03e132fa86b4bbfa5868a7fa1be804f9d220c4f914ddc2f8e140f5f8dbcce7f89089aef8552d96f75ea2e8f72d1440f6a56801f696e03ef5e965fdf50f73d4f4e5e058f4bc1a41f4ba5e77f4a13d35f3f3bca5f3e6bdfdf2b06126f15e3fc4f1258005f0072691ef45a989ef18e3f6eec8a4dfeec84a2ceec17343ede92845ed65d124ed641f0ceca9e150ec9530f8ec30d88bec2d486aec24d236ebaabef5e8755efae7fb4921e7f0d49ce79dd1e6e764c13de7084fcae6cf64a1e6adbb8ce61dbf77e5b26741e55fcd53e528e679e4e627afe3d67993e28a556ee23429cae16258e6e0902350dfb45692df931cd7
  | 5, 8 => 0xffaad520
  | 6, 0 => 0x4149bbcb413f45b740bda86c3fbc9c7e3fb6bc293e2f4fbf3bfb07063a777c6b399ca66b39746691390346af37f6284334d6177a343d686b32b10830327c7d0432624a7831f158042f9ed8a72f6d269a2efcc05d2ed2432c2ec86fcd2dc6a8722d299f7e2baa31592a75092828938e01285a2086270d52a326fbef9725a9ce352329fa6321232dd12100ebab2001ca001fa5db851f691af11da82f8a1c751f171be960571bde04401b53de3b195f74301886e889163e719b15d43e8b121598db101b59110f85a7b30e1f18990d14f4620b8b0e640afefb05092ea5f508f8b39005304ddc052795b204c36f2001fcf0900182928b0122ea900112603d00006513
  | 6, 1 => 0x77e32820778349ad76ade485747577fd7445d9ac7295c36871fd1459704f405f703c28f270235e056f6675296ed843656e66862c6e0a7dd26cb46a0c6c6881536965654268c5b7706877815a674d25b66711cf2a6685bbcb648c8d7361c1332d5f3e9b105ee01e1c5e540abd5c2c0a365b9ff6d75a03f5eb595dcf5f58eee86358b410995842d63c55796df9546d3160523d81b051b16e515185ea6c4e47719d4e2ffb6d4dab238b4d74c1dd4cd6c34a4c65983e4c0c82974abf1a164a6a4d96499f19ae473ecbde449839e4444e756c44460e5c4441741443dfc31f43bc545e438ca30643008fa742e5c3df429af5ec42831b0e421a8dd241fba8d241b06599
  | 6, 2 => 0xaf7648c1af2a4383aeea3562aea1600cae1a988cad8e852dac97ef53ac092051aaf972f6a9550c6ba8fc939ca8c1066ea6e0c42ea53a4606a4d17b18a44567b9a3b1d4eba3491945a05639b79fbd8aa89f6683e59eafbb8f9d5df0fd9cfe46fe9ad404d69aa1fb479a15e7e89816f0069734d2d79673bc879480bef1928b072690b5a53b8e9d0f008e72be008cd8e3ec8cba4ab68caa87f38c7e9ded8b14505d8af957958a3d1f0a88fa7fb38785bcf083cd2fa2827b89de8201200281357f02805aa1da7f6599de7f346c797dffc10e7d1812c87d0dd7437be157c17bdf91897b1581c77ad1c2707aa3c0637a55d19b7a3913617a1ea622799e7086787827fa
  | 6, 3 => 0xe7ad1545e72101e6e714b859e7146636e708ad03e702f0b4e68852d7e66f4d47e5622edbe5537acfe4c76770e39686c1e1c2782ee02f146adff5a6efdea8d90cdd262fd3db720a32db4b5afbdab5d8dfda226944d8b6a7a5d857ce59d7e10fc0d7505545d6b15031d614e71ed5fe33e3d51ec44dd46e68f6d3798aa9d378c9f4d21a5b9ed0da2292ce755129ccee59c2cc3269eecc003137caed9e76c9f928a4c8dd8265c823c24cc5ba9f02c2328e76c17980f9c164af82c0e48d2fc0ca2c5ebfe7c344bf6964e8be12207ebdb61824bcaa5343b8be70f9b80761e7b79a6cebb70e598cb67a6c83b5810d73b4e69fc1b4d3ee5bb447dafcb12a3107b061d295
  | 6, 4 => 0xff343c92ff18b6cdfe6b3c8cfdf10938fd3c3506fc3f9204fc32b63ffbdcfa7dfb534a36fb439ac1fb2e9981fa367c55f71871dff68c5e80f66afed4f4e5e058f4a6a8c5f3ab496ff2500e80f24fe464f21735f1f204cb47f1fa7d4df18ea2a4f1258005f10fecfaf0f73589efef21a6ef50b761ee343dd0ed35f4afed28a316eca9e150ec65f564ebdda1e5eb0c2bfdeaf3f0ade9c8cc3fe822043f
  | 7, 0 => 0xe8865fd0e3c1d732e335c3d3e054aec2dda09adcd3b21256c50133acc2be4c71a323d1d6938a29818cff9f0a788d028576e6845d6eaa85556921a5eb6888f6dc66c80b75390efd9136487f0130ead9672f8f293226460bbe1c168bed
  | 8, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8080808080808083003300330033003cccc0000cccc0003010301030103010888888888888888b3333333000000008c8c00008c8c0002000200020002000
  | 0, 1 => 0xcccc0000cccc03030303030303030448844884488448b3003300330033000000cccc0000cccf030303010101010c000c000c000c002303230323032303
  | 0, 2 => 0xcccccccc44444447030030330300303cccc4040cccc404101010101010101044004400440044023232323232323230ccc0ccc0ccc0ccc330033003300330
  | 0, 3 => 0x44cc44cc44cc44cf333333300330033c0c0c000c0c0c001212121212121212c040c000c040c002300230023002300c400c400c400c400323032303230323
  | 0, 4 => 0xcc0000cccc0000ce223222322232223c0c0c0c000c000c33333333101010100c0cc0c00c0cc0c2211221122112211c444c444c444c446222222200220022
  | 0, 5 => 0x4c4c4c4c4c4c4c4e222222200222222cccc00cccccc00cf3330000003300008c8c88888c8c88891111111111111118800880088008800303030303030303
  | 0, 6 => 0xcccccccc0000cc021212121212121214440444044404442222111122221111444488884444888b33333330303030340c040c040c040c2222220022222200
  | 0, 7 => 0xc8c8c8c8c8c8c8cb200320032003200cccc8080cccc808222200002222000000880088008800880200020002000204444440044444401111131311111313
  | 0, 8 => 0xc0ccccc0c0ccccc030003000300030cccccccc0000cccf313331333133313c888c888c888c889333133313331333cc008800cc008803030202030302020
  | 0, 9 => 0xccc8ccc8ccc8cccb300300033003000c0c00000c0c00003303330033033300cc008000cc008003333222233332222cc44cc44cc44cc44033003300330033
  | 0, 10 => 0xcccc8800cccc88022000000220000008800cc008800cc03300320033003200cc00cc0ccc00cc0f330330033303300888888880808080b030303330303033
  | 0, 11 => 0xcc00cc00440044033333333110011000c0c0c000c0c0c03333000011110000cc0ccc0ccc0ccc0f200300032003000888888880000888b333333300330000
  | 0, 12 => 0xcccccccc44cc44cf333333311110000cccccccc0ccc0ccf3333333020202028c888c888c888c8b2002200320022008080800080808003333300033333000
  | 0, 13 => 0xcccccccc0c000c03131313131313131cccc00000c0c00033333030333330308888808088888083300000033000000ccc0ccc0ccc0ccc2220222022202220
  | 0, 14 => 0x8888800088888003322332233223322cc08cc08cc08cc0a22020202220202000cc0ccc00cc0ccf032303230323032cccccccc0000c0c2200200022002000
  | 0, 15 => 0xcc80cc80cc80cc833003333330033330000cc000000cc00000030300000303cccccc00cccccc03311330033113300888888cc888888ce020000020200000
  | 1, 0 => 0x88cc88cc88cc88cd1111010111110100c0c00000c0c0003330303033303030c0008000c00080033333333030300000000444400004447310331033103310
  | 1, 1 => 0x4444000044440002202220222022202c8c0c8c0c8c0c8c0303131303031313cccccccc4c4c4c4c101010101010101cc00cc000c000c02222333322223333
  | 1, 2 => 0xcccccccc0088008813301330133013388888c8c88888c8e222222022222220c000cc00c000cc03300330000003300c0c0c0c00000c0c3232000032320000
  | 1, 3 => 0xcccccccc00c000c3000000030000000c0c08000c0c08003330000033300000c0c0ccccc0c0cccc000303000003030c8c8c0c0c8c8c0c0033003000330030
  | 1, 4 => 0xcccccccc0c0ccccd113111311131113c0ccc0ccc0ccc0cc003000300030003cc04cc04cc04cc07020302030203020cccccccc00cccccc222022202220222
  | 1, 5 => 0x80808080808080b232222232322222000088880000888a022202220222022c0c0c4c4c0c0c4c7333333311113333cccccccc00440047333333301010101
  | 1, 6 => 0xcccccccc00000c0f3333333000022220c0c08080c0c0809111333311113333cc888888cc88888911111331111113300cc44cc00cc44cc303033303030333
  | 1, 7 => 0x88808800888088033333333000011110c000c000c000c00033000000330000000000cc000000cf333111133331111cccccccc000c000f333333300000033
  | 1, 8 => 0xcc880000cc880003300331133003311cccc0c0ccccc0c0c01100110011001100cccccc00cccccc03300220033002200c800c800c800ca020222220202222
  | 1, 9 => 0x3333333033333330ccccc8c8ccccc8cb333332233333322c0c0c080c0c0c083322330033223300
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x201003
  | 4, 0, 0 => 0x20509144021509144020500144020912014020504134020512114020503104020e030f402050e0d4050c0a0740204030b4020504074050a09034020508074020506034020504034
  | 4, 0, 1 => 0x240509144020c01074020c0323402050e224020521144020901034050e201f41e051d03402050c1c402051b0340209140b4020e011a4020519144020503184170504034020c16034
  | 4, 0, 2 => 0x50c0e2e40205042942d2c0e0340209120b402050912402042a0b40205120040205092b4050a092a40205042a402050414402012928402270e034020509264170509144052509034
  | 4, 0, 3 => 0x52503114020509354020e01294020c0e344020c0e33432050912402051b2a402051411402011a28402050731402052a184050c0a2f41e050e304050e202941705042a40205042f4
  | 4, 0, 4 => 0x2050400402050c364
  | 5, 0, 0 => 0x205430e00502050e034250205414003502053f3e075020e033b0b5023d0c0e3c50002050403402050e073b502050e033a532050c1228502050c0e39502050e0311502050c0e385370c0e030b5020e092a0b5020903280b5
  | 5, 0, 1 => 0x205400348502054b0e03502053f074850205210e2a502050e12485050c0e25035024a0e093c524050c0e1450205492a28545050e034850205090347502050e03465450e03290b50205440e075020c07280b5052c0c0e035
  | 5, 0, 2 => 0x17050c0e14502050e073a524050c0e2a502570e0356502050e07115020e03550b50205540e03502050c074750205530e03502055209035050c0e0351502050c500350205490e03502054f0903502054e4d03502054c03285
  | 5, 0, 3 => 0x450e03480b502050c035d5020e03460b517050c0328502050c0e2f502050e0746502050903465055c0c0e0350205292a28502050e0742532055b0328502055a0e035050c0e03595020e03110b502050c0e26558050c0e035
  | 5, 0, 4 => 0x67050c0e03502050e092f566050c0e2a565050e0311502050e3c00564050c0328502050c6328502490e030b50205620e03502050c1d61502600c4d0350205490e07502050e002f502054b0e075050c5f0e2a55e050c0e035
  | 5, 0, 5 => 0x20c0e2f0b502056a1d035020508032850205690907502052a284851e050c0e2a51e050c0328502050c0e30502604d090350c0e03590b502053e0e0350205410e03532050c0e2a502050e682950205690968517050e092a5
  | 5, 0, 6 => 0x205720348571050c0e03502053f0300502050e6b7056f050c0e03502050c6e14502050e042a5056d0c0e0353205090328502055b0e12502050e1f2a5170c0e2a0b5026909030b50205031f285026c4d0903502050c0e6b5
  | 5, 0, 7 => 0x2053e0e075020575032850205410e07502053f0903502050c0e2b502050c042a532050c0728502050c0e74502050e096b5050c0e0a2a5026c0c4d0750205490e13502050e0373502050e1f3b502050e0930500020509144
  | 5, 0, 8 => 0x2057a0e2a502050c0e79502606a0e035020c0e300b502050e2978502054d092a502050c1d2a5023e0e030b502410e030b502054e0e2a502050e6848502054e0328502050c0e7751e050e033b502760e290b5320c03280b5
  | 5, 0, 9 => 0x1e2d050e0351705490e03502053f07005020c0e3c815026c0e3c2950205800e14502050e0977502057f0e005027e0e037d5020c4d037c5020c0e6b0b502050c40035020e29070b5020504032a5027b6a1d03502050c0e125
  | 5, 0, 10 => 0x2050c0912545050c0e07502050e873b502050c0e865023f09030b50205800e2a5020540090350205090385502050e121a502053f09075020584090350205408303502050e0912582050c03285710c0e030b545050e09035
  | 5, 0, 11 => 0x20509038a5020c40030b5020c3f070b517050e0329502050c4007502050c0785502053c29285020c0e120b5020c12012851e050e0346502054d03115050c890328502055b2a28502576a0e03502570e3c29502050e88295
  | 5, 0, 12 => 0x450c0e070b502050e0331502050c1207502150c0e03502050e298f532050e0329502050c078a50205038e28502058d29075450e09030b502050c038c502050c14285020509120358b050c0e2f5020e07480b502055b0e035
  | 5, 0, 13 => 0x205092a28502050e0370502050e3c1f5050c0e9103502050e0300517050e03485025b0e030b502050c720350205900903502055b0e075027b6a0e2a502055b09035027b6a032851e050e03295020e88290b502054904035
  | 5, 0, 14 => 0x20512292850205760e0050205092a14567050e031f502050c0e94502050c9007502050e1a03502050e2a3b502050c0e685026c0c03475020503283b5023d0c0e78502050e9303502050e83035050c920e03502050c4d2f5
  | 5, 0, 15 => 0x2054d29075020c9b039a5026c4e4d0350c0e91030b5020e03000b50205190e0350205990903502050e0398597050e033b502050e0396502050e09685020c010328502050c0e955020c2a280b502051d0329532050e03485
  | 5, 1, 0 => 0x2050e2a4650205032846565050c0e03502054e0e6b502050c1d30502050c990750205490e14532050c0e125020c0e680b5000205042a4020e93030b502050c4d6b50c920e030b502050e2a115024a0c3c28502050311285
  | 5, 1, 1 => 0x65050e0903502054c0e035050e0320485050c0351285020e07000b51e0e03480b50205210e0350205490e2a502600e9e03502059d032950205490328502050e780051e050e0748502059c0903502051d0348502051228485
  | 5, 1, 2 => 0x2050e292a502570c0e3c5020569092a517050c2a28502050c2f28532055b0e035a1050c0e0350002050912402058d03005055c0c0e2a502050e03a0524050c0e03502054d07485020e09070b59f050e0346502050e29145
  | 5, 1, 3 => 0xa7050c0e0358b050c0e03502050c0ea6502050c2f14502050e293b5050c5f0e03502490e2a0b50205a50346502050903a4502058d0903502050c0e355023d0c4d0355e050c0e2a502056a0e3050205a30e03502050ea2295
  | 5, 1, 4 => 0xaa050c0e03502050e1448502053e0e2a50205410e2a517050e0903502053e03285a9050c0e0350205410328502050c8d07532050c2a2850205762928566050c0e035a8050c0e035026c0c4d2a564050c0e03502050c0e635
  | 5, 1, 5 => 0x56d0c0328517050c0e075027b6a0e30502056903115023d0c4d07502055b12285020e292a0b5020329280b502050c6b2850205440e2f50205031146502052907285020c0e88ad502050eac48502050cab03502050c30285
  | 5, 1, 6 => 0x50c0e0a035024a0e3c2951e050e0903502053f092a502050e03b1502050c03b0502050c2b28502050c12af58b050c0e07502050e0403532050e090356f050c032850205ae0903502050e031f5170c0e030b502050e08035
  | 5, 1, 7 => 0x2050c1d03502050c122850205490e29545050c0e2a502054e0e035320c0e030b545050c032850205750e0350205760e1f597050e0348502050c0403532050c0e07502054d030059f050e0348502050cae0750205430e295
  | 5, 1, 8 => 0x2051d09035020509122851705490e2a5024a410e3c5020e031f0b5050c0e0320502050e071f5020e2a480b5020328480b51e0c0e030b50205b30e29502057a0e0350205072848502050c402a51e050c0e07502050c0eb25
  | 5, 1, 9 => 0x450c0e2a0b5024e0e030b502050c1d075450c03280b502054e0e0750205800e035024a0e3c48502054d0700502053f03115b7050c0e035b6050c0e03582050c0e03502050c03b550205121a28502050c0e61502050e29b45
  | 5, 1, 10 => 0x2050c9d035020c0e12015050c890e035026a0e03bb502055b0e2a502055b03285024d09030b517050e292a502ba0c0e8f5052c0e03485b9050c0e03502050e292f5b8050c0e03502054d09075020c1d030b5020c12280b5
  | 5, 1, 11 => 0x2050e038e502150c0e2a5b60c0e030b5024a0c403c53205032928502050c0ebf5026c4d0329567050e03295020c4d070b502050c0e145be050c0e03502050c12bd502059b09035022d0e03bc5050e250348502150c0e145
  | 5, 1, 12 => 0x205030028502050e2f485025b03280b502050e03c2502050c3f2f502050e6b29502050e03c1502055b0728502050e0914502050c0ec0502050e30295020549042a50205410e3c502050c9b07558050e0348502050c0eac5
  | 5, 1, 13 => 0x20c0e140b59f050c0e03502051a032850205c70e29502050c6828537050c0e035020509032850205c60e03502c50c0385502050c0914502050e29c45029b09030b5020e3c290b5027b0e03c3502050e002a517050e2a485
  | 5, 1, 14 => 0x205440e03502050e1229502057f0e29545050e0329502050c07285024a0c0eb450205c80e295020572033b502050903145020c9b070b532050328485026c4d0348502050e033b597050c0e035026c0c4d6b502055b03bd5
  | 5, 1, 15 => 0x2050e035550205090728502050c071450205190e2a502050c403c502050e6b4851e7b050e035020c0e01035027b6a0e075020507002851e050e2a4850205400329502053f290751e05032848502050e30485020c0ec00b5
  | 5, 2, 0 => 0x2050cc9035
  | 6, 0, 0 => 0x2057f0c0e07602050c900e036000205490e03502055b0c0e03602050c6a0e2a602050c6a032860002050e0346502050c0328af602050c0e039a602050e0329566024a050e0348602050e030748600024a0c0e3c50002050e0311502050c3f0307602c5050c0e036
  | 6, 0, 1 => 0x2050c990e03602050c032a28602050c0e0300602050e03290b602050e03291f6027b050e0329602050e4d03296026c054e0e0360017050c0e2a500020569090350002050c0e2f502050c0e2a146020c0e030b9a6026c050c4d036024a050c4003602050c0e2a286
  | 6, 0, 2 => 0x2059c0c0e0361e050c0e0348602050c0e03bc600020e03290b5027b050c0e3060002050c0e6b502050c0e036860002050e2907502050c0328bd60002050c0e30502050e09030060002053e0e035000205410e035000205760e2950032050c0328500026c0c4d035
  | 6, 0, 3 => 0x205690c0e2a60205760c0e0760205690c0328602050e09030760002050c0e1250045050c0e035023d050c0e03602050e0307006020c0e09030b60002053f090350205760e0903602050c0e0907602050e03480b6027b050e0348602050c0e0700602050e4d03486
  | 6, 0, 4 => 0x20c0e03070b602050c0e0378602050c0e03a4602050c8d0e0360205490c0e2a600020e03480b502056a0e0329602ca050c0e036026c050c0e2a6026c050c0328602760c0e030b60002050e07485024a050e0903645050c0e030b60002050c400350002050c3f075
  | 6, 0, 5 => 0x2056a0e0348602050cae0e0360002055b0e03502050c0e03bb602050c0e292a602050c032928600450c0e030b502050c0e0356602050e8703486023d050c0e07602050c0e03136026c0c0e033c6024a0c0e030b60205490e032a6024a050c0e07602050e0329286
  | 6, 0, 6 => 0x2050e0300502050c0e031f602050c0e038f602050c0e03ad602050c0e2a48602050c032848602050c0e037d60002050c2a28502050e032848602050c3f0e2a602050c3f0328602050c0e3c2a602050c033c28602050e03292a602050c0e8803602050c0e07786
  | 6, 0, 7 => 0x20c0e030b7d602050c4d090360205a50e0348602050e03483b602050c4e0e03602050e09030b6027b050e0903602050c032885602050e4d0903602cb050c0e0360002050c0e68502050e032a48602050c0e1d03602050c0e12286020c0e88030b602050c6e0e036
  | 6, 0, 8 => 0x2050e0907502ba050c0e03602050c9b0e03602c5050c0328602050c120328602050c0e03816026c050e03296027b0c0e030b60002050e0700502050c0e070b6020c0e030bad6001e050e03485027b050c0e076020c0e4d030b60205690e0329602050c0e4d076
  | 6, 0, 9 => 0x26c050e03486026c050c0e6b60205690e0348602050c0e03c3602050c0e3c296000205490e2a502050e034846602055b0c0328602050c0e03af600020c0e070b50257050e0329602050c4d0307602055b0e0328602050c0e8703600020e09030b5022d050e03486
  | 6, 0, 10 => 0x2053f3e0e03602050c0ea2036020c6a0e030b6027b0c6a0e03602050e032948602050c6a0e0760017050c0e03502050e090328602050c0e031460002050e292a5000205032928502cc050c0e03602053f0e0329602056a0e0903602050e033c296020c9b0e030b6
  | 6, 0, 11 => 0x2050e2a48502050c0e03bd60002050328485001e050c0e0350205760c0e2a60205760c0328602050e09032a602053f0e0348602050ca50e03602050e033c4860032050c0e03502050c0e033b6020c0e03280b602050c0e0728602050c0e092a602050c0903286
  | 6, 0, 12 => 0x2054d090350260050c0e0360002050c1d0350002050c122850002054e0e03502050c0e031160205520c0e036024a050c0e2a6024a050c03286020c0e032a0b6022d050c0e03602054f0c0e03602050c0e072a602050c03072860002050e031f502050c0e03476
  | 6, 0, 13 => 0x257050c0e03602050c0e03b46026c050e090360205690c0e6860205690e0903602050c0e2a1360205430e090360205b30c0e0360260050e090360002050c4d0750205490c0e03602050e090311602050c430e036027b050c1d036024a0c0e033c602050c0e03466
  | 6, 0, 14 => 0x2050e09032960002050c0e14517050c0e032a602050c0e032f602050c0e9e036027b056a0e036026c0c0e030b602050e032900632050c0e03286026c050c0e07602690c0e030b6026c0c0e4d0360002050e3c2950205690c0e0760205690c090360002055b03285
  | 6, 0, 15 => 0x2050c0e2a0b602050c03280b602050e09033c6027b050c0e2a6020c0e03290b602050c0e2a8f6027b050c032860205760e0329602050c0e2907602050c0e4d2a602050c4d0328602050e099e03602050c0e037c602050c3e0e03602050c410e0360205760c0e296
  | 6, 1, 0 => 0x205840c0e0360002050e033b502050c3f09036020c0e033c0b6024a050e0329602050c0e3c07602050c0e036b60002050e092a502050e0329076000205090328502050c0e072f602057e0c0e03602050c0e0330602050c6e0e2a602053f0e0903600027b6a0e035
  | 6, 1, 1 => 0x20c0e03480b602050e0348bc60205760e0348602058d0e0329602050c0e0748600020c0e2a0b500020c03280b50205c70c0e0360002050c0728502050c0e03c46020c3f0e030b602050c0e4003602050c0e03856024a050c0e3c602050c3f0e07602050e0903486
  | 6, 1, 2 => 0x27e0c0e030b602050c0e1203602057f0c0e03602ba050c0e2a60205c80c0e03602050c0e038a6024a05410e036
  | 7, 0, 0 => 0x205690c0e03602050c0e032a602050c0e0328602050c6a0e03600020c0e030b50002050c0e0750002050e0903502050c0e030b6027b050c0e03602050c0e4d036024a050c0e03602050c0e030760002050e034850205760c0e03602050c0e090360002050e03295
  | 7, 0, 1 => 0x2050c0e034860002050c0e2a50002050c0328502050c3f0e03602050c0e033c602050c0e03296026c050c0e036
  | 8, 0, 0 => 0x2050c0e035
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 28
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 52
  | 8 => 44
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcd219907e60fc03f807c07f8006ed2ddffe00000034800006900
  | 0, 1 => 0x3f00de1f19fe3327884f67879f00ff01fff185a03203cc0039e973
  | 0, 2 => 0xfff2d23ee7fdcfe03fc07c01680c9021200ffa5fcdfc33f9be067c
  | 0, 3 => 0xf9f2d3fffe183fe03fc07f116e2f80ff000e1a5c3243cc803f807f
  | 0, 4 => 0xc0ff21e0dfa5bfe303067ff968008c01186c3bd87e47fc8837000e
  | 0, 5 => 0xff32de60dc01bbc3ff87f80060006ed2ddf225a441834b00398073
  | 0, 6 => 0xfff01e003ba477e40b48048e991f6e2cddffe01cfe30b460306960
  | 0, 7 => 0xfeeffdd9c1e783c33f86000690000e001c0180033e40b487f996f3
  | 0, 8 => 0xff01fe6181833ffc07fff9fff3ceef3ddffe5bff183cb07867f0c
  | 0, 9 => 0xffefffd901e603c03f8067879f0c00f201eddfdbbfc7ff8987860f
  | 0, 10 => 0xf60fec0001a4003c34f867079e0cf3f3e7fe1ffc01b80317c7ff8f
  | 0, 11 => 0xcf02121ffe42401c00387801600cf3f3e7901e6001b80377ff8600
  | 0, 12 => 0xfff2d3fffe5803ffc33ffff806207ed2fd8c1e5800034807c07f80
  | 0, 13 => 0xfff00e1f3bfe77c000007c67f8c00cd219801e403ff3ffe036696c
  | 0, 14 => 0xd2019fde7fb3cbcf9006690c37f0cfff1dfe3bffc0460006900
  | 0, 15 => 0xcfcf3f99ffe7fc3c00780398073ff0ffe1fe1ffc01bf4b78006900
  | 1, 0 => 0x36fdedff005a000000007c67f8cc00f201ffe0000244048ff87ff0
  | 1, 1 => 0xf002c000c5a58bfb3ff607980f3fff2de602200473c003807fe9ff
  | 1, 2 => 0xfff001c63e187c1ff4bf836696ccf0f3e19e003c3e300467807f00
  | 1, 3 => 0xfff0c19801e403c03f807807f00ffffffe1180233e33fc6186060c
  | 1, 4 => 0xfff01fff265a4fe3ffc78018003cf1f3e3919e633ffc37f837006e
  | 1, 5 => 0x6200c5eddfdb81b8037007690ef9dff3bffe5bffffc300fff8011
  | 1, 6 => 0xfff00e7ffe01b81880317ff96ffc6ef2ddf3e5a7ce7c34f83f807f
  | 1, 7 => 0x60d2c1ffe02441c0038180060000f001ff23fe47ffc001fff800f
  | 1, 8 => 0xc00f2019e3e7c7dcffb998086013ff0dfe61c1838c38307037696e
  | 1, 9 => 0x7fe7ffcfeeffddffdfffbe33fc667879f0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xaac9b5934f0e9fd6ff2dc5241a4aeedbddfff0003d6ff2dc5241a4
  | 0, 1 => 0x3af1f5f55936b1868e0d67a71f40a4034955900022920d26fbf3f7
  | 0, 2 => 0xfffa4234113023d6ff2d80000004102021ffffffdd6df2db2c3c58
  | 0, 3 => 0x71b3c37fff382eab26d602120428a483499e9c7d32d28da3adbe5b
  | 0, 4 => 0xc50e0a17dfbfbeab26047ffc0005f767ef3cb8f976d69dad774c0a
  | 0, 5 => 0x55364a75dd36bbd6ff2dfadce0bffffffea2248463930f22a9b253
  | 0, 6 => 0xfff8349f7b7ef50408085256c4a5b5276bfffc94c8206045776dee
  | 0, 7 => 0xaeedbdd1c98793ffffffd256c4a20a18144103021444908a889211
  | 0, 8 => 0x5f767ee4103023ffe0d26fbf3f7aeedbdceb6f96f3d38fa5564dac
  | 0, 9 => 0xefefbfd9e9c7d28226046fbf3f7cf4e3e9fffffff7d79fa9858e0b
  | 0, 10 => 0xfffffff08181023930f267a71f4cf4e3e9df9f7f2bbb0215564dac
  | 0, 11 => 0xcf4a021fff404154d929fadd211df7e7ef1c98792bba0d27ffce0b
  | 0, 12 => 0xfffbc37fff4847ffff2dfffe042efefbfd1c98792ab26d67ffffff
  | 0, 13 => 0xfffe0a1f7b7ef7d6f929fffffffaeedbdd8a1c143bf3efe5766dec
  | 0, 14 => 0xaeedbdddfdf7fb3db8fb5766dec30b1c1755d36bbffe0d247261e4
  | 0, 15 => 0xefcfbf99e9c7d02900d20000000fffffffbebcfd6bbb6f75044c08
  | 1, 0 => 0xbefdfdea22484554d929f7e7dfc8a48349fffc94c00000067a71f4
  | 1, 1 => 0x51124231cd879abb36f62a9b253fffe4a6a2248473d38285776dee
  | 1, 2 => 0xfff9814e36786ebbb6f75776dee8a483499e90692ab20d25256c4a
  | 1, 3 => 0xfff98110010002ab26d672c7c58aac9b581480692bbb6f71858e0b
  | 1, 4 => 0xfffe7eea26484eebe7d78818203df5e7eb55936b3ffe7d79252c4a
  | 1, 5 => 0x4240855ddb7b82900d25574daeaac9b59fff4ed7ffe100fffd211
  | 1, 6 => 0xfff8001fff069154d929ada93b5efefbfca224844c2c705aa9b253
  | 1, 7 => 0xaecdbd9fff00011418281858e0b0000001eb7f96fffe101fffc000
  | 1, 8 => 0xe5af8b59e9c7d3d6ff2d88082013af1f5e616382c8286055564dac
  | 1, 9 => 0x7fffffffffffffffffffeab26d677f7dfe
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 27 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 27 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 205 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 205 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 205 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 205 then wireAt i else 0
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
  | 4 => 28
  | 5 => 498
  | 6 => 257
  | 7 => 15
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe9f58ad8c54a3f03b63a046fabce5deda8f485f49cd75a399aca0c4a94a7dc9593dd004891ce049c874fecef83a38af27f9b4f526b6a1b7e58cccfee4789abf644afd3fd37ae951536855a5333c2b7f6298ef0fa230b3af8161c6d3b1342954212686fa205181b98011c0c30010fdff8
  | 5, 0 => 0x1d6304f51d47768d1c268fea1c19758a1c168bed1be960571af59c0c1ab53ffc19e4467b196fc93f194cb7f118ddb82a18ba632d17bbe0f9172fcd9a16cb27d5151b0496147a7c80141ad48512b99d0411a0a4871140fc8c11209ddf11131edc10542b001012b0eb0f21d0cc0c0a754b0bcdfec90ba6e7190b223e470a9004e40a6bb1630a6959050a577d370a105bd40984487509457f870926bdc108b46d510885685107fcdf9a07ddca4d07bf9dfd0743171b073683db06aa707c06309e93062ef8e405939f6505460e400503f254041d69fa03dcc74b03762add031682e202e7937f025b80200186dbfb0143920100f793e6002ddea40022abd6001ef22b
  | 5, 1 => 0x3ea21b4e3e2f4fbf3de4ba6e3dadc2533d9a85b93d645c853c22ab2c3bc843553bbe622c3b8b77f63b69e60c3b67fee33b520a7b3a053c9838b19ffd38a1b82a387d97e83878328237bd499c372b649f35c7e0313571c34b34e4fc0532de71b932402dfc3160beec30ead96730c5db7e30695a84306431562fba40c42ed5ee352e4bc8302d9dc9ab2cfb0de92c12107f2bfc163c2ba307122b85fd202b71f0372b5a78492ace64ea2a8726532a4db8d82900eaf5282d5b7c27eddf88279d668726fbef972657b8b625fbb05c2526fd3b24efeb7b24975e572119b7322117028e2059eff11f7adc311f64525e1eeec8d21e3d2a951dfb0b3b1dd19c921d6efd9a
  | 5, 2 => 0x5592dfe1557b8ce75558c17b54f392c754ef798854df82c754ccae1c54a84f8e545f861052b907e852aea61e5219bace5206daeb51ce77955185ea6c50df79e850a0404650984fb4506ca34050679c775042a0434fd4ce254f46a9314f144b1f4ee049cd4eca9d804e6e95264e47ab054e13d6ee4dd2c7b14d62d0454c6c50864b7bde8c4b7b5c0b4b16b6464aaf75764a01891e4992788d47f60a54477d02e946494fac46350c6645d684c145d28bb44561afa3448e8e3e4427d1bf43f04a8143ef412443b7a26a43a3fdeb43880eea42fbfb8b4265108f41e2ae0941ca2d2141aa547b40be9267402ec5c33fa2b2643f8b38963f54407b3ef055283eab2a6e
  | 5, 3 => 0x78f1195278da8141788d028577bd5fe776e6845d7664b0d17616e1bf755479d474b91d2273d30eba71df452971743e2d715a0d7b707a98f96f5d8bf06f228fcc6ed41ad16eaa85556cbbb0a86ca3de666c2f9d496c2a87346b58fd9469c82ac3696882c868ec708a687157ee68530c13672a002a67067b7c65d7414f659d34596598ae6b65977ff5655ffd54653667d8643146f663f6b63163b4cb7f63993af06321c48a62e48f466162d3346148ca435f5e0a175ed1f6b85dfca2905d2b78905bbab7295bb1a5a3596b183d58dc3f4e58c2c6fd58a25c2257f6541e57dede3957cf90ec57b304335782a839576d064b57395e09571c48d5564fd5f6562eb4df
  | 5, 4 => 0x9d5df0fd9d3508ff9cc899ef9c9593999c09803a9a5b310699fc58f099e722f797b2bed29717db64960c40aa94f909f793efc99193528bcf92483101923b0f8d921f31fe91db6792912274d190d9263990b1111f909fb8be9078b3d68f52eadb8e9e20458e0d6bbc8def666d8dad76368d74ee898c30b75c8bb96af38b9a53a78b3393c38aa135d78a95e4a58a7c6c0189160a618881321087d0eee18744db82859e5d5a84abcfb184239c78841f0ebf83f4b854839976738369f977825e5f1e824e3a2c81ddfd0780dd25877f8487257e2207d17dee71b17db4083e7d625e527d091a197c5d4f377bdcc3a57b1581c77a55d19b7a0328987983773e793b12b4
  | 5, 5 => 0xc29f156cc26e32b6c1e21f57c1db5b96c1484303c0dd3bd2c025a39cc005b8d0bfa9b076bf945abdbf8ac02ebf36bdaabf08475ebe9deb95be7f2574bdbf0631bd0c99d6bc62ae5bb9e4b2ddb94c0b03b9129d88b87b88ffb7c5cfa5b6fabea2b6624b37b4460784b31dc959b2b1d796b29f895cb225c437b1b59e8fb169e113b153f9fcb0ddcdb4aee94235aea1600cae613c3bae3da3ddad99e53cad52f39dad0dd1ddac968142ac870c4cac0c5b3dab225252aae08e24aac00d43aa891528aa638a54aa41410aaa33f9e4a9fd01c9a9f5fdd1a8fc939ca7fc5461a7577fd9a6cb6c7aa5106563a36e1e3da281c3b0a1ce8097a1b9fec99fa271e89ed7959b
  | 5, 6 => 0xe53cd649e3c1d732e396dbf0e35b19ffe34e8640e335c3d3e2f23494e2ddc9e3e2662135e1ad33e4e0fd5f72e0416f9edfac3494dee986e2dd65a284dbaf6da6db235a47db1bac41daa30027d8533a3dd841d448d7ac0d61d7125c9fd6acbc15d6848165d5b2602ed56c6246d5323613d4f9f116d35372eed2dfad39d2b425d4d268e29bd23b5029d1af3ccad1aafd7ad1a10dfbd10a0a73d0d20906d0ae0219d06f392bd045f5a7d005d540cfa23d38ce70bd0dce6bff3bce30327acdd42a20cdcd228ecd7c0010ccf06f32ccc8653fcaf58248ca65a23fca2ce393ca175a9eca06cb65c98c1f0dc5f5664fc4221afcc3f79baac3f543e7c36b884bc32b28cb
  | 5, 7 => 0xffe05dd3ffdad9cbffa1cb45fdc24390fd544cf5fd5406abfcc7f34cfcb2afc9fc4c5065fba0c843fb7fdd86fb19ee34fa1de244f97a6a54f92b2245f91c018ef90c0a31f87ff6d2f840d258f840163bf7b2175df7a45ecbf6d978aaf5eee4daf4f0202bf499ce99f480820ef3dfe92ef3191857f282b742f279b02ff15c5119f0dda8d5f09bc323ef9c6387ef298d01ee9d79a2ee69f427eb901c2eeb068c51ea46b83aea23ecceea159c91e9fdb248e8a03a12e87d6ea6e816ae42e7698b58e670b3e9e631eafb
  | 6, 0 => 0x4637ada745e6331445ab9a48456c2c50449fb97144099ede43e2c35c437d8b7f42871327412fc6e54108eb6340a3b3863fad3b2e3d66d2943bf7aa8e3b801f053b0295e33a7c2d04393df5b338481177383c175337bbfe1836641dba3537f899345536ba3426683c33dc4ed833054d3b32de71b9327939dc31a0703c3182c1842f0e75e22e2278742d46cbe42c9b71eb2c7bfa4c2c349de92bfda5ce2b03e4a92af4f3c328cc107f2839a410256e45e72442a683243ffb44241d2fd822b8f4bb1e0a243f1dceccb81db81c0c1c024ba31a81b71a14bf84b514afa1aa145aaf3b136346e8124c7d470fc4edaa0ef334200b696a0e09457f87079f015f018aaa50
  | 6, 1 => 0x87cc0abb87049659857113ac845c2425837ea78481d6f8c081a26f4a817645f3802e4f707ec897517e8c62627c5e53997c198fe07b80e0d17a809ad779bff56a79847ba0794d8385793fb7e7793edcd278da1caf78a708d876e61d71761bee36747a5434744bcd4e73ee40d5710d2bc4709e1da7709cc6326e5917de6b5a01f66b153e3d6a7c8f2e69393e0e6921a5eb68bba3c767f91058653667d8646a8f586466c53a5dcf7d955d23fe4c56955d3e55b9b0ae559928b054eedf1654a275ab53c6dd0053afe0cf5376c973524699ac50cbf8084ecd458b4cb2e00e4c076f6a4c06e7864b7b5c0b4b29f2c94a9ddf6a494068f6492d0f8d489a46fa466690fd
  | 6, 2 => 0xc9c77a93c7d0788ec7a5af52c700fc03c6f4cbfec629fa66c4fc9f90c4b1e4c3c330bf9ac208d707c1ca31ebc1a35669c13e1e8cc047a634bfbe005bbdedfb5eb6fe88c0b6ac893fb61bbbcbb3a11441b341e3d2b2b79cd3b1b6a2f1ad86a125accf08efabd57362ab5134f3aa73dc03a6821376a5e25b97a5176a28a3a83b7da323d1d6a2811074a15495c9a0ffbe86a0ef6cd79ff788ff9f9677639ed5c8239e8e17399d1db10699574d219930719f98cb39c29852f4fe97d4c16a97d0469897443339957dc1d393f13410938a2981938715459360afdc92bc0a0791ef97289132a1138ef3375c8e8ba3f68e58c91a8b84ec7a8b7f2d7689de6e5288ab1481
  | 6, 3 => 0xfbf13dc3fbcfc1b9fb7e49c5fad67edcfa1ee6a6f9de27a8f9da22edf94173def908b37af8a471ccf7808877f6b9c127f64c7153f62dadc8f5453742f3dfe92ef353d5cff34c98b7f22bfdbbf09884d1f072c0beee3f4a8eee30414eedbeacd8eaadceb4ea79f822e8865fd0e6a9fc4be6804f56e5b56f84e5295c25e4f948cde3d02452e2484714e0d29abde0a604e7dff51e1cdf94332edf2c1c95de4e9ff4db02d8fad95c5ad2d8d4ca31d7f91da1d72e4c09d6f01d8dd6cd5221d612a0ecd5faf238d5b63666d5a5aaa8d51f45a8d4547410d2dc5e6dd1ac01dcd1673e23d1205bcad0ce8f14d024fb53cf0da3adcef24d01cd133ccacc187508cb6cbea2
  | 6, 4 => 0xff630257
  | 7, 0 => 0xf5eee4dacd7c0010cc9e836fc7ac3e4dc57e2f84c2a4578bb9bca21db479dde1782e51cd755479d4672a002a653667d8433ec2911acbddc71944d73e
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1a203100000910088000048080400001400a2000010840100000d02108000042908400000000e10000192401000010830480000480824000034480200001024010000002038800000301c400001000a200000822010000040018800006208040000304c0200000244210000080008800004000c400003040e20000020051000008400880000000000000040085200002180510021050008c00224200c6014424402300
  | 1 => 0x140710000100314800004008040000310842000018a6210000000018400008219240000044062000021062900000d10088000062004400002100a2000018803100000c902880000601004000004840200001a020100000800388000000004200001000e200002026410000012200800002090840000400c9200000040510000006028800006881440000344842000010807100000810288000042080400001040a200
  | 2 => 0x18201100000c4028800006080c400003240e200001922010000002018800002881c400001440a200001924210000081038800002081c4000031080200001022010000085008800004200c40000214062000019264100001002108000040908400003140e2000018a2010000104304800002800440000300022000018003100000c8038800006408040000314842000012203100000d02008000064108400000000a100
  | 3 => 0x18a4010000085038800004288040000320802000018007100000c010080000648044000032406200001086010000081008800000881440000204062000008201100000410188000060814400003100e2000018a01100000c50188000028100400000440e2000019001100000c8018800002000440000304802000010a05100000c002880000429004000034440200000a240100000510088000048880400002000a200
  | 4 => 0x310400000008220000000c1100000006288000000214400000018020000000c8100000004008000000210400000010220000000401000000064880000c11008000062814400002440e2000008240100000c802880000609084000040484200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x20001010201000000010000000302020002010102000000000100
  | 5, 0 => 0x1a0519121118170516150e141312111005050f0e070d0c0b0a09080705060504
  | 5, 1 => 0x1e301c2f2e2d2c2b052a1c2928272625240c0b230c0b2221201e1f1e1d051c1b
  | 5, 2 => 0x30281d0a191809300a091516133c293b3a39380537050f1e363534331e321931
  | 5, 3 => 0x28183d4544312c2843152d291613153b181642133b413140212e3f3e0d053d19
  | 5, 4 => 0x2d3a05051d29434c403f4b05051028214a490f48472e2a3e383d27262e463e1d
  | 5, 5 => 0x1006524a5104500f3f10384a390f18053c4a054f05384e054d39383e292c3729
  | 5, 6 => 0x5432105435b5a5905053b0c1211580e571d070d5638554e54051d433f530f05
  | 5, 7 => 0x54f3f2e2c1e3d055a055a1c0423134021235f5e5d491d0c0b3943050523315c
  | 5, 8 => 0x1d641e0c056312110e0519622330050421070504380605511d1d311d40611d60
  | 5, 9 => 0x2d2c1e0a092c051c2e3e3d232821050c230b0515661621131e1d3b65192c0d37
  | 5, 10 => 0x16264f403c3a0a6c09193f3039100a6b3c4a096a0f3a38690e68056705291e1e
  | 5, 11 => 0x7227263c2a2e2e3938273e3d26373d4337287115160e131b3b702a6f0d6e6d27
  | 5, 12 => 0xf06511d0539793838783c37773a3938050505374a05290d5a15432a76757473
  | 5, 13 => 0x3112431d05110a7c091e04193d304906510d387b0d04317a2843434f3f103c4a
  | 5, 14 => 0x54f82810e051e3b102d072c5a3d80050b065149497f237e4f05217d31054343
  | 5, 15 => 0x8685513e8406516d133c834f1d2a05051211
  | 6, 0 => 0x8b188f18888b058e88058a8d3a8a058a8b8a8c8b408a8b8a870589402d188887
  | 6, 1 => 0x2d8d3a05052d403a892d403a898d8b0590888a2d883a8a2d8e052d2d403a3a89
  | 6, 2 => 0x18872d189218058b8b8b8a188f8788058c058e0540058a2d903a2d3a88909188
  | 6, 3 => 0x8888408b8b888a05408a8b8b188718928b051840888792052d3a3a918a8b8d8b
  | 6, 4 => 0x2d929005058c0518888c2d403a40892d3a3a8f3a88400505408c8a4018188818
  | 6, 5 => 0x901840888f88058e8a902d403a89918a8a052d052d8e8b058b90898a3a912d3a
  | 6, 6 => 0x8b91188c188d88881888188f888a058a188e8b8f888e8b188a878b928a188a88
  | 6, 7 => 0x403a40058b8818878f40922d3a3a8c2d3a91928d9105058d2d40408b402d3a40
  | 6, 8 => 0x8a
  | 7, 0 => 0x50505050505050505050505050505
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_29 roots_29 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 8 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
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
private theorem z4_64 : ∀ i, 64 ≤ i → i < 66 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 64 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 66 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 (range_split z4_48 z4_64)))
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
private theorem z5_512 : ∀ i, 512 ≤ i → i < 513 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 512 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 513 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 z5_112))) (range_split (range_split (range_split z5_128 z5_144) (range_split z5_160 z5_176)) (range_split (range_split z5_192 z5_208) (range_split z5_224 z5_240)))) (range_split (range_split (range_split (range_split z5_256 z5_272) (range_split z5_288 z5_304)) (range_split (range_split z5_320 z5_336) (range_split z5_352 z5_368))) (range_split (range_split (range_split z5_384 z5_400) (range_split z5_416 z5_432)) (range_split (range_split z5_448 z5_464) (range_split z5_480 (range_split z5_496 z5_512))))))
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
private theorem z6_288 : ∀ i, 288 ≤ i → i < 295 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 288 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 295 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 (range_split z6_192 z6_208))) (range_split (range_split z6_224 z6_240) (range_split z6_256 (range_split z6_272 z6_288)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 23 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 23 → Z 7 i = true := (range_split z7_0 z7_16)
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

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 16), (1, 17), (5, 13), (5, 21), (8, 24), (9, 13), (9, 25), (11, 43), (12, 13), (15, 13), (29, 13), (15, 47), (18, 16), (20, 16), (19, 17), (19, 51), (20, 21), (23, 21), (29, 21), (23, 55), (26, 24), (28, 24), (27, 25), (29, 25), (27, 59), (29, 61), (31, 63), (32, 48), (33, 49), (35, 43), (35, 51), (37, 45), (37, 53), (39, 47), (39, 55), (40, 56), (41, 43), (41, 45), (41, 57), (42, 43), (44, 45), (46, 47), (50, 48), (52, 48), (50, 51), (52, 53), (54, 55), (58, 56), (60, 56), (58, 59), (60, 61), (62, 63)]
def r1sG : List Nat := [0, 1, 5, 5, 8, 9, 9, 11, 12, 15, 29, 15, 18, 20, 19, 19, 20, 23, 29, 23, 26, 28, 27, 29, 27, 29, 31, 32, 33, 35, 35, 37, 37, 39, 39, 40, 41, 41, 41, 42, 44, 46, 50, 52, 50, 52, 54, 58, 60, 58, 60, 62]
def r2sG : List Nat := [16, 17, 13, 21, 24, 13, 25, 43, 13, 13, 13, 47, 16, 16, 17, 51, 21, 21, 21, 55, 24, 24, 25, 25, 59, 61, 63, 48, 49, 43, 51, 45, 53, 47, 55, 56, 43, 45, 57, 43, 45, 47, 48, 48, 51, 53, 55, 56, 56, 59, 61, 63]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [34218525593616]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 75
  | 6 => 943
  | 7 => 1383
  | 8 => 331
  | 9 => 21
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xe171d4ece0402588dc546c1dd3d6f08bd3965758d33d1f1ed24c5b9ccb0fef37ca2c4488c8317937c4d22e5ac3a863fbc0ddb6e9bb5f67d0b59d4012b09c213faddc1e57adc7cec2ac92e454ac0d4272a712aa76a126dd1a9073eb298f204e258e993cc68c145058864c3e8683861fdd7f4f80fc7990e6d3793903bb77e6e170735bed1d72262db66981db0d61f49cde5cce5b0c5608098454b46c805489871a5400d2f25237bf324e626b284e560d574be0bbde4a6a53ec4a69c0e849083e6147a3a23f44e39f573f04ea1b3b9128b1337c4f1832b9ee4531a3f0e02ca0e2fb29cadffb271ac5b92307b3521d0870a419a0850c188a87a70488b1810485544b
  | 5, 1 => 0xfe844e2cfa4571c3f7b477b2f550105df06a5848ef5604afed5b795fec7e9eddeb5d4fede6bbe35ae6792417
  | 6, 0 => 0x106028630ed412910ebbd93f0e41d12d0d400a290cebee260cd40e240cc8909e0cc356d40c6917d10bc4475f0b423c7b0b1384960ad01fd40a82070f0a67d9260991e6f108dbeb2908da8ebd0891850408819e68087c1dd2083e49ed07cccfe506df5a2406cfc260066be4a1065dac4e065c9c530623b3e3061e424f05feafbf05cff2a205ae029005a62d8605944a7505270a0404eb98a004ea178b04e694b904dff77c04bc8c7d04a3760704961681046c3de80461a218045d5c700452908203f476ae03d7f6f603a5c5f8036e340c0338911602c210770293062901cc18d60145eb2d012e580501127aad0111d14500d8b8ac00a5d8bd004dcf0b003c319b
  | 6, 1 => 0x21015aeb20b8b41c206c5326206861012052703a1ff1b6471fab1e041f45144e1ecd1ef11e2ae0cb1e24f8d91e1efa3d1d3aa7c81cac96b41c44bcf61c1599361b2e47981b2654db1ad7afce1aa321ea1a8b1b361a3bfc5a19c9a45d19af85b7198165bf18f2009e18f1e0ff18a7c618188acb581881d3331854b588185079251823078517e9571917ae56c517a983b51768d2171744391216eb41f41653b51b162d5969162bc25615e7a7c815c666d3153566f814ca52ab147ef5f014374e1a13c43e8913bdca4a13231fa31305454c12e5bd5c127e2dc71242e7ba123c72a811fb4e6d11e3299211d7ef9e11a381da115c6996110f279611044ef210627617
  | 6, 2 => 0x326a059f325138d33227e91a31ef11a531e9ed9e31a9ca4c308c9c663037a9f73014026f3004ab2d2f7403fe2f61ca712f50329d2f1dd5df2f1ce9512ed4e4e52e2882aa2d1ec9192cf578632cc2e1282c28467d2bbdc1dc2b92f3482b90edbc2b8d48da2b8853bf2b7b2a6c2b4b6c9c2acfb73f2abfd0732a79b9ca2a5f46b72a13ff2629e92372297bdf5028fe0f6928f7c19328da1e8428d7ed952821593d281a309b27d5427827ad3382279c8c56275ebdd12749b95026bf62dc269cb737268a31b725fb634625b00b23250570af2467df3d23ee2f3f23e9890d23c7824b237012fd23614b4723381f102336430622a90e26219e71c42181d02f2106391b
  | 6, 3 => 0x4674caa64652fb494621313c45d7393445bc8d854584a8da452933fd4493bcc043aeabfd43274b5042d219aa42a612a042648ab2421217cb4188959440d01bc440a80355405963fe3fe049583fca2f6c3f2ab8223eba323a3eaa01bf3e78d1473e4b39e53e406e643e2392943e20358c3e131b623e0c609f3d6c27f73c921dac3bf4216c3bb498f03b9122773b31814d3ad87bec3ad6f9ee3ac6892d3ab662273aa084683a37d9293a1955313a154e3e3a0f880c3923ac9b3910e61f39015fa138fb2727389dd9db38146e5e37a66d92371099dd365fce4c35edac5935ec6ed0352e08f935244af234a46e8533c746993336934e32b102e032a25130328037b3
  | 6, 4 => 0x53418ff253259c8b528ba82a526f522652525774523c535c5216f82b51c0b43d519fb7f850bf8c94509cee08509bdee45048e01b50466c0e502d555f4fe207d84fcf68cb4f8554394f50d9824f0b5c1e4ef59eab4ed33da94ead6f8a4e560d574e3cf6f44dd34fd24dc387464d9b31d64d9554844d6736b64d2f632c4d297b3a4d277e854d1be92f4cf6243f4cc325754c7b4d4f4c46b0874c419bf44c2f2a6a4be3af604b435d6a4b332ac04b2e56834ad96ad34ac6f2314abbfc154a947ee74a93f3674a7b34264a41762b4a0ceaa749b0369649452249489a2ddc485d7829482177eb477cf2c9472aeace47280cfa46ece97846b04d6f4697748746923e04
  | 6, 5 => 0x6686a627654d164e648b549463e61c4062e877a9628356246254f2fd622fa07061e0931961c2524b61adbc4d6191ad8660d9da3760ab4afc6088218b6003235d5faeebdd5f971fdf5f3aa0115f0b580f5e7b29505e7ae2a85e3ea0675e36987d5dd6bc4e5dcd2cec5d3ad7725d2ca3d85d18604e5c9a7aff5c7419c25c4ee6d35c4924645c3f2ed35bab66745b7ee2035b4c0f375b0501555ac0402d5a30b8cc5988c82a59480505593c8cb2591c1ac55912c4d459061988581d04cc57fed18057cf284356fabbfc56de6aeb5638dab8560c524455fd5e3455a3142355923680550b875654aa8bb0547495a5539db6585378f0ac5358270a53461b9053460cee
  | 6, 6 => 0x7a5f7d377a1192487a06d6bc7985360c78cf405078c7e131783ce3877715e691770b7209770a07e8755c54bb752193d774d4339c74b8a4bb748a3643744fc7e8742269ea73b6c0a3739b990773862b5d732a2d26725a149772129b3b7201786271b9291471818d00717fb99871749cd2711343d870f844cc707ab615703c5c11703a416670304862702f688e701cc9816fac50eb6eff9f2f6ee930126ea8d27b6e8a57aa6e59ee766e244c326e1290706d4033bc6cec19586cc4668c6ca88dcd6c9e44f86c881ddd6c34c57e6c3110166ba128906b282ae46af8dbcc6ac894dc6a5674b76a26d70569d759a3698df6746845bb2a674a3c8066fb611566e65a8c
  | 6, 7 => 0x8d44b0e88c6a526f8c59ca478bf2e5478be2b5d48ba18d268b9380fc8b758b9a8b465e478ae12d7289c6fe5989958b4788cac05e883d13ff881cce3787cc5dc287bbe83987a571e3879b44d18795abea87955cdf877749ce87752bc78758c18a8748c1cb86ea21c48662d6b88540b2c08522ab628513217684a934f88497b84e847687cd8467c5d5840023d782d641638268718b81c73dfc818603e2816252d47ff911617fef7e1c7fbe28387fadfa5e7f2441567ee1fb797ee026c87e87ba457e1a8da27df97e2d7ddb48837cdee9bb7c9c47897c8b0a017c2f9a247c19682f7c1655787bf477397ba2dc987b57ef157b397e367ab07a737aab16bf7a9c00da
  | 6, 8 => 0x9bafec879b78b6b39b7630b39b5a11829b4ab5569b4381079ae8977a9aa677f49aa658559a9045a09a68b9b79a3f42ae9a04f07b99d77edb99854e20996e4c5f995dfb0b98ccae3898a3f6b5985a4971981e77aa9816ded397e039ac9790e3729763474796d1179396cd5bdd966f13439600592495ffe3769595f60c95766cf09573e73294ddea35947d607993f4a9cf93cfc1ca93b84f739357e774934dc0c5931c292b9315db55930c7e2692e1a27292b44ca2929c95149272efb491f95a5a91bbac1490bad0f9908bc94c90705095904583b28ffc3bdb8fd6766b8f9b9d3c8f9536378f238a718ea451be8e85f8ff8e1a03428dd6386f8dd1b13f8d7f6509
  | 6, 9 => 0xadb534fbad97de55ad59dd11ad4ab855ad456512ad34da69aca72afdabfdf723abb7b6cfaba84d11ab3ecf1aab1393c0aaf0990aaad9fe61aac54b4aaab300a8a9b6b65aa90b591da90505e1a8df8797a8c81b81a86953a7a81eb995a7b032f9a767a963a607e506a58e1376a55783fda54f9b0fa53e9d11a5248a53a49dbf7da423b76ba3e457aca37098d1a35559c1a34cb244a31f7963a31ee171a2b19ccfa22e56cda22bba7ca1d7a0d4a1d36498a148a9e4a0fd2790a0a03422a07de80ea01bf82e9fcd58d99f73cd2f9f5a9f109f27a0469ebc74fb9eb8d2219e20302b9e14d28b9e0594469de5605b9cdacc319cc140629cadae869c0d2b679c0c9466
  | 6, 10 => 0xbd643552bd43b64dbd2b9f8ebc8bf70ebc59f51cbb941f65bb5d6644bb35f830baf10a0dbae82ed9badda656bab9333dba85afaaba525131ba4966a4ba142ac7ba00219ab9d0157db9b7bc41b9a36dfbb99d7b00b9787be7b951f93bb91a054eb90fe1c7b8f1576bb8cbd2b8b8c3ab01b85b10b6b8495882b8128eeeb7f16994b74692a4b6f8cb53b6e34129b6d62c14b69a9a5ab66075fbb65fb5b6b65a1bcfb614682fb591758eb52d694bb527a96ab526fa8cb501ec56b4da15d7b487daaab3eb253eb3ce5058b3aba9c9b3465393b2e9f5cab2aee0efb26fe5c5b1c7d7c2b0ce6731b0cbc05db0b057c6b092e468b01de298affaf912afe641d8aef1b274
  | 6, 11 => 0xcf237e82cf1ac149cee3da82ceddf290ceba124cce524e79ce524198ce2e73cecc63d009cc105253cbce550ecb150d8ecaa63b4dca7ab314ca66950eca425810ca1f0fddc9ff1029c9ed7504c97eb36ac958b9d3c8d772e7c8d66a2ec892e91ec8786f4fc865d042c8331f11c732a36ac7075427c6d4555dc6923384c68ce00ec66d0095c60083a3c6005330c5ec5a1dc592f9ffc57d6a28c57815d0c57395a4c4eb2033c44ed28ec4190208c335a4c1c281472ac21499c5c20d9c93c1f38e53c1e2a3e3c1d36fc1c174d986c172d3fac0ff66c8c06ea990bfe19f84bfdea8bdbfd809eabfc12de5bea4eca8be91629fbe6d90e1be6b0682be3ccf7cbdb728b6
  | 6, 12 => 0xde326bcede04896cdde152bfddd4da65dd5b9d7fdd4846e8dd427520dd28b23cdd04e1cfdc30b4fddc1f9224dbcd687ddb165e8edb0b1a3bdaeefb15da75a2feda18d001d9ca6aadd9c563dad9ade901d96c5648d94f66cbd932c066d86b37b9d8519e47d7b912f2d7af8455d76e5278d75e4d7ed719902bd6e7fb10d6d0c106d6c4d667d63b0b7bd620fd3bd5ed0988d5c5f327d5a19fd1d582dfbcd5809cddd5805247d51b03c0d471500fd45a27bfd43bd96ed406cecad40578d2d3ac1036d34e23a2d2fc41a5d1ae1c1fd19dd96bd1967f2ed15f2c9ed1559bcfd13f5a29d13e3a2ad1197ad7d0badad0d07afd8cd06bc51bd04859c8cffb3b6fcff16e4a
  | 6, 13 => 0xf0e13fa7f0b925d1f06a5848f067201df0489c25ef9ee473ef2dab38eee7ffc6eee57745ee930f68ee1e3d99ede96da0ed4151dded26504cec5db309ec4fbd08ec21d27aebc68e43ebc16242eba41da4eb1962f0eb192dd5eaaee259ea567be3ea0d97dee9edca66e9ecb13ae8f87f2fe7e4a3fde7a0bc0ee797c298e7819e36e6c2cbc5e628524ce5312cefe5114535e4ed425ce4b12939e48f55c8e47d96f9e45c23cde4561051e43fd2bce424f07ee3c576c5e3773ac2e36adbcce34e370ee3491cf4e2eb3060e2116640e1c23a3ce1c034b0e1b91466e1340053e0f88a77e0402588e00ddaf5df15296cdf057706def6d3a6dea3e84dde80c970de7c141a
  | 6, 14 => 0xffdf7749ffd18c8cff9200f4fe6a8b46fe4db89cfdeddb8cfdd66935fd524285fd4a1691fcc840cafc9c7df5fbcf01c3fb2efc8cfb2c2c1cfac303b4fa4d8129fa435109f9c8027ef9b34ff9f98ad724f8cf3b10f8cef56bf893d1a6f7a54eebf78fa28bf77e1e9af701fcd8f6c2a24ef677e409f6326a1af5b19abef579061df48f45f9f452d988f38100f3f33ba8f5f2d5beedf2c8c5fdf2b2e774f2529ba3f23ae7f9f23ac100f1db16eaf1b3c5acf18093a8f160c841f1481ebd
  | 7, 0 => 0xb018c320a8d848b0a77b80e0a562c3b0a2865050a0b8f2909f7e23309ae89cb0991e6f1096bda97094d632f0947584e093e001f09324348092c900108fa529f08f32b0408e2c15c08ddb12c08743952083e49ed081e38160731c38a06ccf79f06874486062aae2805f7bab905bebe8205944a750587e53a055246b40506b13c04c4721704ae5f620488d7a504887fe704886bb1047666c904230a3d03990875036e340c035eaa200340b1c903319c1002d3543102c210770297dd02028b734b02770f340269a966025ddeda022ae0100200d1f901c2b8fc01c222a00179afc80177624f00daf8f000d9d25400d2e9cc00b3fa3500850ab700776e2800432002
  | 7, 1 => 0x152a8e2c14b2799f14a90ba9147e6fab147314ea144be1ce144b6c20143703d213cf3d2a13c1f59a13b0cffb13b048af133de208132972df1319824c1306360812ca5ad012a720401280c9e3125859421203d81d10ea2a0610e6e94c10d6a0d110a3a207109b27f81099d7b0106fb9701054d13c1005fe0110043c270fc937ce0f87f9b40f76273e0f63c1eb0f2ba65c0ee5fdec0ec17ddb0ebbd93f0e8677ed0e793df60e77fb720e70cb270e3849a90e15ff570dde25be0dd5094f0da49af20d9e9ef70d86dba40d781f670d12e8400cfb2fe10c870b670c55c0050c2ce1d90c206fbc0c1dbad20bc8660a0bc225b40b2fca420b11c6cd0b0f5a520b03a6c9
  | 7, 2 => 0x205a50c12038dafe1fff2c111fed371c1f92d1c81f6135ac1f5f37011f45c32c1f05ef361f02433d1eebbccc1ee455e71e55d3ed1ddbf8b31dcffa031dbd10441d9432181d7d22351d61a1e21d0b20141d0357da1cf18bab1cf168b11cdaa60c1cccfab11c540e1a1c4e26281bd246171bc09ddd1bbd7c7a1ba2597f1b8fb5441b5f32721b2654db1b1246761a9f88d11a84e4be1a5b607d1a45016b1a329d981a2a190d1a1912d41a13f9bc19f498b919c8f67619c43f5d198f01e518e1caf4188acb581849b63b1823078517a983b5174f1da617141a6916e9edc916d92f2b16cf221216992b53162e40e115f7766315839792157a8c30154ab0921537748b
  | 7, 3 => 0x2c9e63792c197c892c18839d2bd6d1f12b90edbc2b86ab602b552be22b3ad81c2afad14c2aaeea0b2a5079202a4542e92a3744eb2a2ee33b29f55d0729cc71f829bfbae329b1067a299ac3e528e47616288de8a12874b973282f3dbf281cc7bc2807398727d54278279af1f52774ad7c27475e272712da9126e31d5326bbbe5626ae38cb2682138a260f9b8a257859f825745cd5255e7bcb25261eb1251798ee2514583424d6385b24abcc21248a45722478c2f724536db023f25ef323e81a2223e6692b239b23b9239a5deb233f5d2f2268518c2264a50f224e398b21cc0ddf21aa7490216e464c2168dba021289ec9212859a62123956b20b8b41c2067abda
  | 7, 4 => 0x39a9d874398d3f37396e89c6396e6aff393f39af3914513c3900be1338b7b45a38a98755389716f1383fc86e37c7ccd337c282eb36dfaa373695c074369213f7367528ab3667ad593658a7ea363cf23e36149b0335921b4e3590f999352e818b351138163501ae2a34ffda553482f22f346750873462b20a341aa60433fda96533cfa1cb33cbf54e33bcc2c633988fc1338ca5e933733214331593223303042432f5620a32e7487932d3adf932cd9bd43284e9743256fe3f3154875b30ebc7cb30e888ae309b66802fd7b8fe2f23f4a82f1305c12e8378502e8169c62e7c25962e2207a12df6655e2d1697c92d1506012d0cc7dd2cfb673c2cc5d7ef2c9f1347
  | 7, 5 => 0x45eee5d845ca02494564f9a445604dac44e0db0044c96a084493bcc04481eb89443d160543c3c2f543bb403e43a6dc27438cbde5435cf6d6433ee33b42e32ea542648ab242196e9541f7d54641e4d9174191d1574175ff7f416052ce414eb48341206f7b40fcc6c040f3262b40d08fa3407ad799403f16fd3fd1bedd3fcfe6593fc903e23f74e0123f713d6b3ed0fbd93e72b1d13e6877383e5c52233e54954e3e4d42bb3e2959693e2392943e22cbef3dcf9bd93da7a1da3d4ff2fa3d4cc5133c4920a63c34a86f3c0558583c0343003be66de13bd3e9cb3bac93283b96337a3b8382913b6208a63b31814d3a8cd6963a89dedd3a5366c43a1955313a00546e
  | 7, 6 => 0x519bc83b512280e4511243c050d00c7350bd0427508ec0d6502d555f4ff08eca4fe2267b4fcf68cb4f6d19024f10cdff4efc92d44ec2b0cd4ebc6d654eb74dc54e6d7e4d4e3cf6f44dbaae1f4d6ca8974d4f85ba4d2f632c4d297b3a4d094a224cf63ec74cdff1574cc958e54cc485d94c30f69c4bd18b054bbf5e554ba3be234b8838d24b794c144b6743674b5ac0d24b469ccd4b1ac0df4b16a4394af48f764aa904ed4a9f2e464a3ef3444a2dcf624a0ceaa749fe673049eb6dc749c60b8f49b932bc499ad035499508ce494c87bf493a3d1d4914ed68489020f2485808ec482b184d4803c7b647d850c746fb998146b7a8a0468500684679e471465e481c
  | 7, 7 => 0x5dd236365d61bda05d43d4375d189f145cf3d8af5cbe2ecc5cbc60305cba1b305cb421b35ca40ff75c52b90e5bd0e3475bb688295b791a9b5b743ae65aeb9ede5abdf96e5a948b2f5a636f4c5a57b2e659f844c059f3299659b6410c59581acc594754c25905151058af5a71586eb75b5812d4b657cdfde557c14786579f65b95794bdb7577d114156df74ad56d68ed856d1353f56acd9c05678c9d35639d0dd561247ff560c767355fd9ae555f671ba55eafda255cdcf1955b47feb558781a6557be241552bef7354b6f29854862d00546806ba545781c5543892325418b20353da069f53cddfe6534c295652d4ba33527261b35265d0ca51fe70a551cd9008
  | 7, 8 => 0x6a5b13fd6a3497026a2b09cd69fb3e0169efa64e69cb68cc69b4f08e69b3840869a913b06950f80a6918c7606902429d68e4618068c165fd689dd7fd6809b71d67f45a5f67b7fc416764eb2467351f5866dbd920668ac46f6683c8d3666f0f8f65d51a0a65c9372365b9dfdf6543987465248e646516361e64fd7b5b64ca9ddb64a674f86473daf6646062936452889c6421f9aa63fad21963ae6f3063a8f0e662f01fb562495cd3623a8643617d54d0611de51c60a9e837609fdb1e60230c98601b90dc600f18ae5ffef9ed5f971fdf5f184d575ecc9d2e5e702ca55e68dbf95e57c6735e53fbc75e5246255e4f28b75e4eccd85e3fcaa65de8e5db5de4d543
  | 7, 9 => 0x755d043c75355aa475319e58747445fd7471dcfa7407fdf774078ebc73186c6172f8490072cdeb7f72af9ec672aba3807273ef4a7263a6e27248ee2871eae9a771bfa2437175925c716d14a1711817337089fe63708027f6706c33d2702a428a701cc9816ff3e55a6fe3f7116fe073e56fac50eb6f8b24a26f8b17d96f7fc3866f4515e16f2235ec6f10b1676f04ae7b6ece6ac86e1290706e080ed56dba094d6db722376d6b16f76d652f056d6507de6d5e74536d11f74e6cde98126cd485576cbb461e6cabf0d76c85067f6c6f32596c3d26fa6c2a1b106b93f2e46b38d3f06af29c036af1b7166ad213f76acb9f0e6abb37fc6a8886e86a767dda6a5b2678
  | 7, 10 => 0x81ec3fe281d05969819885df81929ded81726cd58146296a8132342b811edcdb811a24fb811017e280f2681880667980805a51cf7ff45f157ff06b4b7fdffafe7fc9519d7f8f6eb47f19fde47ed267367ecc7f447ea3ecc27e87ba457e7c16927ded56ec7db63edf7da05ad77d5109f17d46421d7ce874927c93515b7c21f1df7bebfb5e7bddce197bc9eff47bc9b1957bafeeb17b7d24d47b7a835879e2a90679368fd27925dcb578fcbb27783419197830040b782322e57818985b77ca71f777bca16877916b69773102027714fef876cd884f76a5252976a4754c7673d9c7765fa8b57652773a760bbd9175c37ae175c28e5375bf3151757950297560563d
  | 7, 11 => 0x8aa148af8a81eef68a28b0a88a02514489a09f6589946a3d89878be7897fe89a897f4f6e895f0d4089361ece8931c23688a1b4e588863ff8887abacb885717d387fe6e3687dcdcfa87dcd4e787db2a0687ac320f877fbba4872613878721719c8720ac06871a19df870e86df870babcd86b58f4486980ac2868cb1188662d6b8863d4efb861697d985db963c85d287f28571ef1a854d7fcb854adc118531b6ac84f1b78584e6136684d9873984c5da8e84b5fb7a84b205a184a934f8848834448457b172840de2cd83b886c183782aca83773052834bd8b1833e204f833d806b830ffac182e19f2b82cbe03382a8e51a8299c66e8267cffd8238deb282136890
  | 7, 12 => 0x9858f5729812139997df09b797a408de9761daab970ff19c96f8379196cd5bdd96b4d00a96b3eb1d9616df0095ffe37695f27fed95bb017d957345a494e8794894ddc5e99498409293f6c08593adcbf99380efa2936ad4789348f8209343802b9320f2519315db5592f2dd6892c4f0f892a9857a92a5185291fbd159917c316a916d387391041c6491039db290d9d81890cc528d90b16332904583b2903157c7902db54c8fdd5d998fa7f2408f8d46918f0723fd8ef771058ee6b0a28ed026018e1017ee8dd32d248d853d788d7f65098d534b9d8d173ef08ce099228cb8757a8c5a88e68c4607438c45bd688c2c2f648c2091f98bf7e0df8bea27a18bad8cc1
  | 7, 13 => 0xa56e28c4a5580d7ca54f9b0fa528f818a526e7efa4ef256da4ea22bba4d5ba61a4a51228a48eb27aa45b2434a45900fea405e777a402b0e1a38b8105a32ab27ca32096c4a31d52f6a2fa2faaa2e8de8da26708c6a237b8afa20255faa1d14e3aa19fe14fa195058ba1656a9ca14f54f5a0b03354a0b02db9a03411019fe231b49fd829379f99b7229f64701e9f44a0429f293e8c9ef14d789e819c1c9e561f909e48511d9e38bfc69dfa2d2a9dbb595d9d3b16c59d1832e59cc820cb9cc4744e9ca303369c5af4d49c4602dc9c395c149c223ffa9bc61ad49b9000e79a9045a09a4d065b9a40dc079a1345ab9a105bf999f5d2c099a43b54999f5e029870839b
  | 7, 14 => 0xb4fe2a63b4d5f187b4cb0fe6b4994de8b484a335b46ee43db444213bb4272dc3b3ed0e76b3c23862b391be5ab38055ccb37a0a35b35f0873b2f6e630b229b465b21e0ad2b1bcbe73b1843fbdb0fc19b9b0cbc05db092e468b066cafcb02abe4fb01483d6aff552f6afc60ce0afa2aebaaf7e676eaf341158aec28149aebe7fa8ae5d78a4ae38646bae04a7e6add95a00ada0ac53ad3b22b6ad014867aca7e99cac264a21abf898a2ab7a95eaab743239ab5fad8cab41b9f5aaeea965aaa42883aa9db08baa6055e9a9c5776ea9c49fd7a9753048a90b591da8ef159ba8c892fca893130ba7f992c5a6c8cf8aa68aafb1a63549e1a60487a3a5f2038da5a09076
  | 7, 15 => 0xc14af64ac130d326c1304a9bc10986fec090d049c07d355dc03061c1c02adb0ec0151dc7c0104a86c0090ca4bfe92dd9bea4eca8bea38046bea272f5be8de401bdaf7198bd7640ccbccbc0cfbc9c1792bc7664c3bc65fccbbc44a856bc3511edbc29645cbc07de1abbfb478bbb905b4fbb5e4fcabb5e49bdbb5d4004bb0a82ffbb02114abadda656bac8c892ba5c4cf0ba50e102ba4b6f21ba1dbed5ba00219ab9ed828db9d44531b9c84f69b97d09f7b94d140bb92ee7c1b91362d5b9115c28b85b10b6b8301fc9b80fde97b805a373b7d8c7e1b7c6a84fb76f3545b74ac1deb749f525b6e3e77ab6e29f9bb6652797b64d442cb601c922b5c1d7e5b58c7be3
  | 7, 16 => 0xce1d0d64cdd0dce3cd6f2e59cd64ff81ccd0a3cdcca16fe6cc4a8bf5cc3a8e28cc3349aacc1ed87ccb36b193cae15587cab9af5bca7ab314ca4936c5ca0a8524c97eb36ac95b70ffc9470ce8c89b3b9bc892c940c8705fe7c86ce2fec85fca76c8587351c7eb46aec7bf2d42c7a2e780c780a010c77fd762c7504573c72b4f53c7163040c6eea708c6cdae09c6829db2c67de15ec66d0095c6005330c5ad171fc59c8ef7c57395a4c52988a1c523f3acc5116e2cc505dae6c4a884eac475cca8c46cb9e6c3806a2dc32e8d08c31a2909c2eeae1bc2edf6d3c21ceb42c1fa69dbc1ed4205c1e95167c1e887bcc1bd7f7bc1a34b96c19b2b03c194ac71c168919e
  | 7, 17 => 0xd69a8e23d678be6bd6576a16d63c81b8d61c7e10d616c04fd60c267ad5cf0cc5d529f395d525e02cd510b5c5d4a6a0aad4851ae1d479403ad457ff1dd44a5d76d4428cafd42f28f9d40a8702d3c76aebd38357acd377781dd350a1a6d347b52bd342e559d336e122d32eab51d32d69c5d31e7778d2eed890d2e18abdd2a192b0d2988a49d28b0391d283550ed1efe4d1d1e6bb65d1dce080d1d324a3d143eee4d1197ad7d1077428d0df3febd0badad0d0b15974d08aa771d087dc06d05d6a24d056d344d0354d02d02d9e58d00d9c13cf81b432cf75a165cf6c39a3cf531ce7cf186fd5cee2a451ce91f4b8ce70a25ece618d3bce3c1774ce3b01e1ce21aeac
  | 7, 18 => 0xe24e1dcde21e5bb5e21ac389e212dcdae1dabb2ae1b5f254e159561fe1340053e128830be05e2a2fe05dab3ce020d982e019ceb3e00fd209e003a00ddf724097df4725fcdf1c9502def6d3a6de6e9542de55833cde4f8b32de368874de2f0a1ede2b016addbe0dabdd2ba143dd1e79d1dcc7aad9dc9a57d7dc66e6a6dc5a0af8dbf4e9d2dbf3646cdbef9039dbcb67addb999280db896c89db6e715edb439f28db1f8f4bdad92ffedac2c13edaae5d27da6b2e4ed9ca6aadd9a5a933d96c5648d93edd14d924a01fd8d122f7d89eff5cd87d807fd8615116d85d3f4dd8261e27d7d6624fd7add915d7982294d782b7f3d713fd92d71253fbd6ba4005d6b2884d
  | 7, 19 => 0xee6a6e1aedde9266edd6a083edb3a456ed76a3f5ed4151dded1e0483ed05aaf9ecf45b25ecf27ea2ecad8a08ec6faf52ec6abebfec65f118ebb0b7afeba41da4eb37a202eb200e01eb0be790eab666dfea8d4603ea82d46bea80ec60ea5a93f7ea4affc9ea274890ea1278d7e9f2566de9ecb13ae9eae718e9be2e73e912394fe9029794e8e8ea4be8d3fbcfe8c20684e8a1fd61e8905076e8590490e820ca2ee80c8df8e7cae636e7c4fe44e7af7646e7a330b2e6f80fcae6ea9e5be698d9d7e670a714e5e6778fe5ca31cde5af496fe57eee56e546e9bfe534e310e4d64d19e44f648be43b0afbe39e7cb3e2ab3f23e2a2ebfbe26ec467e25e5f8de2545274
  | 7, 20 => 0xf8c26b80f7fb39cbf7a4e098f7a3573af771655ff76ee3b7f73cebddf71699aef68bce75f6886c31f681c15cf677e409f64bca9df60fbdf0f6060938f59e82f0f5370b35f51910f9f4bf6271f48b9917f4310ef5f421b0e4f3c5afccf3c4d8d3f3bba2b3f38e76d6f349b72af2d86447f2d5beedf2bfcea7f29e466ef298d48df28ce93df278679af22a4136f229b7f1f2002d21f1faf6bcf1f6a3fef1c57a6ef1963e0cf16af04cf16a2fa6f15b00d9f1246e03f0fb1753f0d3a906f0b24ddef0a433faf082adb8f076716df047f0b2f02258baf01cf0dbefcb4242efb89d4befb6db71ef6b998def231b59eed4153ceed01c90eec40ff3ee7c0b8aee6fbd74
  | 7, 21 => 0xffe879b0ffad4f0affa41e88ff73e0edff7347a4ff43910cff06930afef86276fea80b5dfe9cebe8fe786220fdd6409dfdc1dc86fd9f0964fcec7faafcc33214fcbaaed6fcb7e5ecfc65af11fc1db71efbe6f336fb9bc61dfb909a03fb223626fb21b774fac1f39cfab88f04fab598aafa639d74fa4f11ecfa378408f9fb775bf9f7a0b5f9dcb857f990556ef98c3dcaf97b95c0f91b6819f9158ac7
  | 8, 0 => 0x3a5366c439d4951e383b2726375eeb7f36eebd8f353c0c7f353b279234b106363498ccd634871feb333a65653272b66d3235086e320dc10c31dd47042f8e8f4d2f47a2632e556bec2bda88122b86ab602a2e644829092b6b2592e84225145834239b23b923317c972295353b224e398b2168dba0208341591de052241dd9d3ac1daff8c81b5222fe1b0674a31a84e4be185ece5515ef91881533ba4b15131b18144b6c20117f85751132dff510e6e94c0e793df60d18496c0bcdc8410bbdfb110a1b2f5909d4320a08743952083a517307c71ef9076b9df50747301404ae5f62048e9be003bd77c403990875032db16d02e41be10197615b0101f1f2001dfd38
  | 8, 1 => 0x6901ef896764cc5166de800066dbd92066b984636415ba7763fad21963bebf1763b0c5166399af8262f3cb2a60a9e837609fdb1e6069e45f5fbc9cb25ea9b2d95e4f28b75d92aea65d0d2eb25c9b13dc5aed17a95a6b723f5a6b63795a40727c5a258a4859d6b70d59d4f53358b6b6f856b75c3e554c4e0754a1f72253dc483552ae6a3850b2e07b4f8f778e4f6503814f52fcd24d7209674c68960e4a3775da4a01d25f486da4f448491b2c47a6f9a94792959246fa79ff45ee702a45b7ac424561b8ea44894810435cf6d641cbf2d741672d164034da1140108e773fc10d1b3f6f3bfc3e60a6713d9591df3d5afbe43ca91d533bfafa423bdcb0373a74ed06
  | 8, 2 => 0x987edd2a9840216398147f209734b18b96b0aa6396953ee5964638489558f1de93cf203c91fbd15990cc528d8f398a538f35b2b08e3e17e68d5d76f18bea27a18bc88e528b46b88b8aa148af8a786a838a59bb0288a1b4e58873edaf88436add872939d686af6d4785c9ebd5857d4c3484f8c50f8267cffd81327b98804c5aa3800dab4a7ed093617e0b9a187dce62717d43eb207ce874927afb30307ab941ba79bb382479606c737949fdb37907f024790417ae77c71e6a77974a1f7521ca9874dea68b74c647417415fbf573b2ed3b736b7cf171761505711240067015d47b6ea6f1676db722376ccf6a996cb5f6c46b69641c6af912b26a9de14769167c38
  | 8, 3 => 0xc8587351c853ae6dc83842efc696104dc50b6418c39ed563c2cd7433c19b2b03c03061c1bf4a0935bef2f018beec8e33bd9a7622bc444cb9ba59828cba50e102ba44b8efb9ed828db9e66ee7b9ad9150b97d09f7b8ee932ab8d56787b7d8c7e1b78ac259b6e29f9bb542dd97b538d07eb39e5a20b2ae3ab4b25df19fb249320fb1c5136bb1917528aff69d0caee6ef2aae2341a8acf8079cac656233a96a2274a890cb93a881054fa87a6be5a840e5b1a652c231a631ece7a623721aa5a19c53a4980c50a3c3e2a2a2d5ce1ca1e5e695a0b3da36a0b02db9a024cf9d9ffe9ec49f4c9b4d9e38bfc69daabfab9d914bd69d76da419c32e4659b9bd1129b62afc3
  | 8, 4 => 0xf904ca64f82e31b0f771655ff74ad286f678a2a8f6642105f615faa1f4bf6271f37d2702f30d6975f2bfcea7f1ca4bd1f172e479f112f692f0c4d02ef05b68bdefa7ec47eef7a0fbee75cb34ee2bfc8fedd6a083ed5c3a11ebf3e50cebb69fa1ebb0b7afeb200e01ea849342e8c20684e65f8d3ce60a1520e4e58491e3dfa8a3e3cb6756e370170ee2413ca7e1c61fb0dfc645b2dc1ec7f8dbd7bb68da9e41b8da0210d3d9d16a30d83a6b14d7855a6cd7570834d68d4c1bd5c899ebd566e6acd54d1745d449238fd41957c3d3d30a50d3027b42d227d0dfd1e411f9d08d2951cfe750e5cf42a826cf1b951dcdccf3f0cd0e3977cbec4a2acb3bfedec9420fd4
  | 8, 5 => 0xffda6a15fea2cd51fe6c4d51fe264b1efe14da47fcc79f3cfbd52950fa639d74fa378408f9fb775bf9c60c02
  | 9, 0 => 0xfc19eb1bf261849fe76204e2e1e5382cd0f9f2e2c6b92d9ec2d4d0bab686afd0b2d2a895a98d55bea17d05419c2bdace8f3271f6812fa48b7e6985e26d0235a364559dca4d8e30d03fe6b3ad246efac400b358a7
  | 10, 0 => 0xeb4dbe4d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa0000aaaa0000aa00aa00aa00aa000f0f0a000f0f0a00ffffffff00000000ff00ff00ff00ff00cccccccccccccccca5a5a5a5a5a5a5a50000ffff0000ffff
  | 0, 1 => 0xffffffff05050505ffff0000ffff0000ff0000ffff0000ffaaaaaaaaaaaaaaaaff000000ff000000f0f0f0f0f0f0f0f0ccccccffccccccffaaaaaa00aaaaaa00
  | 0, 2 => 0x5555aaaa5555aaaa0f0f0f0f0f0f0f0ff0f0f0fff0f0f0ff5a5a5a5a5a5a5a5a00ff00ff00ff00ffaa55aa55aa55aa55ff550000ff550000aaaaaaffaaaaaaff
  | 0, 3 => 0xf0f05f5ff0f05f5f0f0f0f000f0f0f00ff0f0000ff0f00005555555555555555ffffffff000000ff0f0ff0f00f0ff0f0fa00fa00fa00fa00f050f0f0f050f0f0
  | 0, 4 => 0xf0f0f5fff0f0f5ffccccddffccccddffffffffff00550055ccccddddccccdddd0f0f0a0a0f0f0a0af0f0f5f5f0f0f5f5aaaa5555aaaa5555af0faa00af0faa00
  | 0, 5 => 0xfafafafa50505050a0a0a0a0a0a0a0a0555555ff555555ffff05ff05ff05ff05f0f00f0ff0f00f0fff00aa00ff00aa00f0f0f0f050505050aaaaaaaaa0a0a0a0
  | 0, 6 => 0xaaaaaa00aa00aa00ff55aa00ff55aa00f00ff00ff00ff00ff050f050f050f050f0f0f000f0f0f000f0f0a0a0f0f0a0a0ffffffff00005555aa55aa00aa55aa00
  | 0, 7 => 0xff55ff55ff55ff5500aa000000aa0000afaf0000afaf00000a0a0a0a0a0a0a0aff00ff55ff00ff55aaaa0a0aaaaa0a0a0f0f00000f0f0000ffffffff55555555
  | 0, 8 => 0x55ff55ff55ff55ffffffff00ffffff0055555500555555000f0f0fff0f0f0ffff0f00000f0f0000000000f0f00000f0ff0faf0f0f0faf0f000aa00aa00aa00aa
  | 0, 9 => 0xff000000ff0000fffff0f0fffff0f05555ffff5555ffff0055005500550055fafa0000fafa0000ff55ff00ff55ff00fffffff0fffffff0ffffa0a0ffffa0a0
  | 0, 10 => 0xffffffff55005500ff00fa00ff00fa00ffffffff50505050ff50ff50ff50ff50ff0fff00ff0fff00f000f000f000f000f0f0f0a0f0f0f0a0ffff00aaffff00aa
  | 0, 11 => 0xfffff000fffff00000f000ff00f000ff0f0fffff0f0ffffff0f0a000f0f0a000ffffffff55550000cccccccfcccccccf00fa00fa00fa00fa5555000055550000
  | 0, 12 => 0x505050505050505f5f5f5f5f5f5f5f5afafafafafafafaffff5fff5fff5fff5fff0aaa0fff0aaa0f050f000f050f000fafafafafafafafaaa00ff00aa00ff00
  | 0, 13 => 0xdcdcdcdcdcdcdcdcff0aff00ff0aff000faf0faf0faf0faf0055ffff0055ffff000000ff000000ffaaaaffffaaaaffff0000aaaa0000aaaa5f5f5f5f5f5f5f5f
  | 0, 14 => 0xfffffafafffffafaffff5050ffff505000005f5f00005f5f0f0f5f5f0f0f5f5ffafaaaaafafaaaaa00ff00aa00ff00aafcfcfdfdfcfcfdfd0000555500005555
  | 0, 15 => 0xf0f0fffff0f0ffffdcccdcccdcccdcccffffffff55555050ffffffff005500ff000055ff000055ffffff5555ffff5555af00af00af00af000505555505055555
  | 1, 0 => 0xffaaff00ffaaff0000000000afafafaf505050505050505000af00af00af00afffffff55ffffff55f0faf0faf0faf0faaf05af05af05af05ffff0f0fffff0f0f
  | 1, 1 => 0xff00f000ff00f000ffffffffff55ff55ff00ff0055005500ff55ff50ff55ff50ffffaaaaffffaaaaffffffff0000000f5555505055555050ffffaaaa55550000
  | 1, 2 => 0xff00ff05ff00ff050000f0f00000f0f0cccccdcdcccccdcdff50ff00ff50ff0000aa00ff00aa00ff0fff00ff0fff00fff0f05050f0f05050ff55ffffff55ffff
  | 1, 3 => 0xfff0fff0fff0fff0ffffffff55555500aa00ff55aa00ff55000f000f000f000f5050ffff5050ffff00000000aaaafffff0f0f0f5f0f0f0f5a000a000a000a000
  | 1, 4 => 0xffffffffffff5555ffff000055550000aaaaafafaaaaafafffffffaaffffffaaffaa0000ffaa0000afafaaaaafafaaaafffafffafffafffaffffaa00ffffaa00
  | 1, 5 => 0xffaaffaaffaaffaaffaaffffffaafffff0f0f050f0f0f050aaaaa0a0aaaaa0a0aaaaaaa0aaaaaaa0ff00ffffff00ffff0000ff000000ff00aa0aaa00aa0aaa00
  | 1, 6 => 0x5500ff005500fffffaff00fffaff002323232323232323ffffffff55505550aaa0aaa0aaa0aaa055ff00aa55ff00aa0000a0a00000a0a0fcfcfcfcdcdcdcdc
  | 1, 7 => 0xfa00aa00fa00aa0000ff55ff00ff55ff00000000aaffaafffffffffff5f5f5f500f000f000f000f00f050f050f050f05ffffff00ff55ff00ff00ff00f500f500
  | 1, 8 => 0xfa00aa00fa00aa05ff05ff05ff05ffa000aa00a000aa00ffffffff000055ffff0fff0fff0fff0f5555555f5555555f0000afaf0000afaf000f00ff000f00ff
  | 1, 9 => 0xffffffff555555ffaa00fa00aa00fa00ffffff0055555500ffff5000ffff5000aaaaaaaaaa00aa00fa50fa50fa50fa50ffff5500ffff55000f000f000f000f00
  | 1, 10 => 0x5550555055505550f0f0f0f0f050f0505500550055005500ffffffff05550555f0a0f0a0f0a0f0a05555555055555550aafaaafaaafaaafaf000ff00f000ff00
  | 1, 11 => 0xfffafff0fffafff0ffffffff0005000555555f5f55555f5f0f0f5fff0f0f5fffffffffff50005000fafaf0f0fafaf0f00055000000550000ffffffff05055555
  | 1, 12 => 0xaaaafafaaaaafafafff00000fff00000fff0ff00fff0ff00cccccceecccccceeaaaaaaaaaaaa0000fffffaf0fffffaf000a000a000a000a0f555f555f555f555
  | 1, 13 => 0xffffffff50500000ffffffff0000050550ff50ff50ff50ffaaaaaaafaaaaaaaff000fa00f000fa00ffffffff00000055ffffffff000000aaaf00aa00af00aa00
  | 1, 14 => 0x55ff00ff55ff00ffdcdcccccdcdcccccccccccddccccccddffaaf0a0ffaaf0a0ffff0a0affff0a0affffffff00555555fafafaf0fafafaf0ffaaffa0ffaaffa0
  | 1, 15 => 0xaaffaaaaaaffaaaaffff0f00ffff0f0050fa50fa50fa50fa00ff00fa00ff00fafafafa00fafafa00ffaaffaa55005500a0a0a000a0a0a0000f0f0f0a0f0f0f0a
  | 2, 0 => 0xaaafaaafaaafaaaffaaafaaafaaafaaaaaaaaaaa000000aaffffaaa0ffffaaa0f0f0f0faf0f0f0faff05ff55ff05ff5500000fff00000ffffcfcfcfffcfcfcff
  | 2, 1 => 0x50f050f050f050ffaf0faf0faf0faf0fffffaaafffffaaaff005500ff005500ffa0ffa0ffa0ffa0ff00fff0ff00fff0ff0aff0aff0aff0aff00ff0fff00ff0f
  | 2, 2 => 0xfff0f0f0fff0f0f0af0faf0faf0faf0fa0a0aaaaa0a0aaaa0a000a000a000a00aa00aaaaaa00aaaa05050f0f05050f0f0000fff00000fff0f0f0fff0f0f0fff0
  | 2, 3 => 0xaa00ffffaa00ffffffff00f0ffff00f0faf00000faf000000a0aaaaa0a0aaaaa0000aa000000aa00ff000f00ff000f00faf0aa00faf0aa000000fafa0000fafa
  | 2, 4 => 0xaa0aaa0aaa0aaa0a000a000a000a000affa0ff00ffa0ff00f0f0fafaf0f0fafa000f0f0f000f0f0f00f0000000f000000555055505550555f5f55555f5f55555
  | 2, 5 => 0xaaaaa000aaaaa000ffff0055ffff0055fffff5f5fffff5f5ffaaaaaaffaaaaaaf5f5f0f0f5f5f0f00f0a0f0a0f0a0f0a000000aa000000aafffffffafffffffa
  | 2, 6 => 0xffaa0000ffaa00000055000000550000050500000505555f555f555f555f0000f0000000f000a0a00000a0a00000ff555555ff555555ffa0a0a0ffa0a0a0
  | 2, 7 => 0xf0000000ff5f0f5f0f5f0f5f0005f005f005f005fffff0505ffff0505f000f0f0f000f0f0fffaffaafffaffaafffaaaaafffaaaaaaaaaffaaaaaaffaa
  | 2, 8 => 0xfafafaaafafafaaa00000a0a00000a0a00050005000500055050000050500000fffff0a0fffff0a0aaa0a0a0aaa0a0a0f5f50000f5f50000ff00ffaaff00ffaa
  | 2, 9 => 0xfaaaf000faaaf000f0f5f0f5f0f5f0f5aaa0aa00aaa0aa00ffffffa0ffffffa050005000500050000a0a00000a0a0000a0a0f0f0a0a0f0f0f500f500f500f500
  | 2, 10 => 0x55555500555555afaaafaaafaaafaafffafafafffafafafffaf0f0fffaf0f0fff0ffa0fff0ffa0ffff000fffff000f00ff00f000ff00f0f0fff0f0f0fff0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x200818060d281014020305d4080e0c80828a0407060040850200c04170b28101a15010314080b0a80810a040700828135020280412002810220a010214080d0500820a0f0700c04015020341409062810160a0482140802038180aa040180802005
  | 5, 0, 1 => 0x2028042103281014260381944a0e0500824a04018084216502038320200a810142403819408020381846a0401888042150200840070b2810061f010314080b010203ca040700c040150207404080b28101c020084d408030107034a1b06828040c5
  | 5, 0, 2 => 0x2028041709a810540a010854080e0500860a04110080e0650700c5e02172810220a010b54082a050900ea04150080e23502038580200a8101a0a01071408031580838a041580818065020a814020ba8380629010a1408270101c0ca040680818165
  | 5, 0, 3 => 0x2038040600a810060a010854080a0108426a380702804375020d8140203a8101a0a010214080a010800ea04070d4041c50207414020428101c34010214080d1980818a04070080c1450200c64020ba8c4060a010854080e0c0085aa040103034135
  | 5, 0, 4 => 0x10060a12085408021e81878a041d828042150203804120b2810062b01031408031900842a04010e80c395020ac040c09a8106a0206001408030105000a041508804075
  | 6, 0, 0 => 0x200c86020e10980849058cc040c6021208602060198080e050080e476020cc040c030018080e1d828040c6021181632010318080e1f828044560200c040c2200180843010300c426020386602038198080e2080818406020087a0c0b04d8080e1f82804086020381402040f980803010202c006
  | 6, 0, 1 => 0x2138062b010318080e2b028041c60203814240604d8080a010308e0062a838a80a010718080e29948040c6021181651010318082a0500838006020380615010218085005008184f6021381402031358080e010182c4c61c0fc14020e0018080e258080c2e6020389402060598080e0103046136
  | 6, 0, 2 => 0x2038060a120318080e0c8c8040c6021387e43010318085f0190c041c602028040c2f0018084e010300c5d60203806020608d8080e01970041c62d8387e0a010318080e01828b40c6021200643010718080e010302c5960200c68020e0018080a0101c0c5862b8387e0a01071808031980838006
  | 6, 0, 3 => 0x2028046a099a58080e01808d067602038060a048318080e25188040c6020380666011958080e320d0041c602038c652010318080e01988041c60d83806330103180861010b82600602038040c300598084e01808385d60211816020e0598080e050241813602138160a010218083f050080c006
  | 6, 0, 4 => 0x20386402061018080a0101c26706021501402060018aa0e01828de1c60200c040c2e90986203050083800602124160a010218080e3700818166020387e020e1b5808030500818216020387632010318080a010200c0060203832020e0598080e050080c6c6020380633010b58080b05024186b6
  | 6, 0, 5 => 0x2038060a010418080e018085c786021dc540a0101d80803050080e7061c038940a01031808761f828041c602118160a0483180803218081875602038040c3a04d8080a010f41806602038e602030b98080311008180062a83806020e0598080e010302c726020380671120318080e0500820136
  | 6, 0, 6 => 0xd838060a010218080e050080c586020280407031ed8b60305008380060203814020e1658080e1b028040c60202c1402081ad8080e160085c676128387e0a010318080e05008400c60200c14021e8718080e018c8480c602038940a010718087a01808b0166021e8060a120318080e05008f21c6
  | 6, 0, 7 => 0x200c146f060018080e01a08040c60203814024083180880019fc040c602118160a010418080e05008c01c602038060a3f0718fa0e01828040c6021843202170018080e05008d44760213814020391d8704605828041c61c0387e34010718f80e01828040c602038041c0b101808770192c042e6
  | 6, 0, 8 => 0x20390e020305980856050081800602038060a130318700e018c8041c61c038320a0107181c030500818866020382a020604d808760199804856020381402062118080e190080c1c60220c220a010318080e1f8d00406602038c202031a18080e01808101e602038043a030598080e1d828480c6
  | 6, 0, 9 => 0x20386602040198087a050080c5860202c2a02061ad8080e46028041c60203814020e1c98088b190080e136078380661010b98080e01808104460200cb802060018080e01854040c6020385461010b99140e01828040c6021e8060a012259100e01828040c60200c6402039c18aa0e050080c1c6
  | 6, 0, 10 => 0x21e8940a011618080e15088040c60200c142b010318080e0189c040c60222c320a0101d8080e4a028041c60203814020624d8080e16028040c61c1e8060a011618080e0103124166021380691010718080e48028040860222c060a0105d8700e0101838166021191e430103191c0e46828041c6
  | 6, 0, 11 => 0x200c040c4d8598700a01030260060200cfe020e25981c0305008389a60203806990103180819010302c006000101c03010514080e0a948040c6020381402042618084605854040c6020392e0a010318087f010300c9661c03814020e1018083b050080e7060222c06510101d8080e018292a0c6
  | 6, 0, 12 => 0x200ce602170018080a011e41800602038c252010218080e2a198048560222c1402039018700e4f948041c60200c1424039c18aa0e1f828040c6000101c35010314088b1d828040760213886020611d93c0e01828041c6020381402062758080e1f8c8040c6020386a02062718088b0101c0c166
  | 6, 0, 13 => 0x222c060a1201d81e0e018081816602038060a048418080e1f8083816602028040c2c801808802980818396020380602510f18620e01888040c60222c06020388d8360e0500818136020390402061018080e50864042e61c0387e0206059808a00101c0c166020280406260018080e1f828de1c6
  | 6, 0, 14 => 0x2038040c0f04d8080e018095616602038040c3684d8360b05008186b6022a8040c0b2a58080e0500818a86020fc68020e0018080e050085a13653a98060a0107180802038182c3960d838060a010318088b4f9480407602038140252819808a02e0080e06602291460a01019808020605880006
  | 6, 0, 15 => 0x200c64020e0018364605828040c60203804080b04d8081905008380060200cc202340018080e01998de856021d814020604d8080e01808181e6020c8040c030018080e1600838166021395e43010198080e570280406602038060a010b58080e01ab4041c6020386402038198080e0c82804ac6
  | 6, 1, 0 => 0x2118160a010b58080e29008389c6021183a02060598080e01808101662a80c14020e0018080a01030e40065a038060a010318080e0500966406188380602060598080e0500818b2602038040c2204d8080e012b00c1660200cfe02062c58700e01ac0141c60200c14020e26d8080e01998de1c6
  | 6, 1, 1 => 0x200c66020400181e0e050081806602038a402060798084605808181e60222c0602039d18080e05008104f60203868020e04d80802030702c0060203866020e04d8080e01854120c6020380602228598080e010300c056020386c0a010198080e05148042d602038060a0e2d5808031100818076
  | 6, 1, 2 => 0x20380633010718ae0e018083816602200040c030e58700e018d0040c602038065c010218083b05008380061c038063301031800040700c040151c0387e0a0107187003010702c006020396c52010318084615028040761c038540a010318080e1a00818066020381402350198084e050080e066
  | 6, 1, 3 => 0x200c1402109c1870b907028041c6020391e0a012ad8080e2900810166020381402061798084605808101660220006020e0e58080e05009560661c039700a010318080a0107080006021d8a80a010718080e050080cb7602139460a010198b60e01808181660203806340107181e0e01828041c6
  | 6, 1, 4 => 0x227ca4020e0018080e5f808181660222c0602268598080e1900818be60700c14020e2f58088b1f828040760200c14240e0018080e150280458602138ac43010318080e01854041065e0380629010318080e0500810bb6128395e0a01019808aa0500838a960203806020e2e9808460580818446
  | 6, 1, 5 => 0x20398602060798080e47828040860203844020604d8083f010302c00602038060a0130980887050080c0061c03806660121580883070d0041c6188381402060198088b0182804216021dc06320101d8080e330080c8560200c040c0b3058080e1fa08040c602038a4020630180846058cc041c6
  | 6, 1, 6 => 0x2038a602063218080e01888040c61c02804060e0018080e0500818c76021d8060a378718080e19008184761c038060a011158080e308085cc6602028040c628018080e150c8041c6620381402060198080e01030da4061c038060a010218080e050080c456021181c34010718620e01828041c6
  | 6, 1, 7 => 0x2330060a010718704e0190c040c61c038060a0132d8080e65028040c6128380602060598084e2180838136021181661010b98080e018081814602324060a011618080e61808101662d8381402060198360e01828120c602038940a011158087601808381662d83814020e04d8080a0103124006
  | 6, 1, 8 => 0x212086020604d8080e010185c676021251e4301031808330103026006020380406268598080e5f828041c60d838060a01041808520103138006020080e060b00180843010302642602038160a010b58080e1a008384060222c1402031358080e1f82804b360203804470e0598080e051bc18136
  | 6, 1, 9 => 0x20380465030f18080e5094804b360780c140206001808031980818006020fc14020e0018080e5794404066022801402031358080b010302c6b61c0fc1402060018087a01888040c60222c160a010218080321808184260200c14020e3058088b150080e16602038e6bf010b98080e578c804066
  | 6, 1, 10 => 0x2028040c670018707601828041c6000101c0a010494080e308085c4061283814020e04d8080e2a028de1c6021d814020307181c0317828041c6020381435010318080e0180802676020381602040598084e01030ba13602038040c0b31999a0e01828041c60200c6802060018ae0e1f828040c6
  | 6, 1, 11 => 0x20387ead010718b67a01828045861c0381402238718088b050080ebe60200c043d0632184a0e050080c4c602340040c0b00184a0e01828041c6020387622010318080e320d0040c602038220a0101999e0e01828040860200c140255801808a4150280407602038a8020e05984a0e0500818066
  | 6, 1, 12 => 0x20a86402060018080e2502804d56020380622120319a80e01828040c61880c1402060018080e50b4c040660200ccc02428018080e1f808186d64f038060a011158080e150c8040760202804ac030018080e0182804d260222c0643012b18080e05009a24060d8380615010318080a0102026006
  | 6, 1, 13 => 0x20387602060598080e57828041262b80c14020e0018080b05008386b602038066f0e0598088b050080e47602038a6020e059808761f828040c6020380602060058700e01b58041c6020389619010b980803050088a00602028043d0604d8080e2b0c8040c602038e6021704d808030500810006
  | 6, 1, 14 => 0x200c1402039ed9b00e01828040c602038540a011a98700e2a028041c602138540a0101d8080e01808022e6020385433010318700e1f8d0040c60200818470b0018080a290081000602038040c0b1018080e0500838c660203804072385980802350182c006020381402061658080e1f82804d76
  | 6, 1, 15 => 0x20380633012ad8080a68008380060203864020e04d80803110080e7060200c040c1d0e58080e30808d0136020387e020e2e9808bf0500818006020380624060598080e0182804016020393e35010318080e6d0080c2e61c038060a010a18704605828040c6020387e33010718080e050080cd96
  | 6, 2, 0 => 0x200c04a2038598aa0e0500818066020381402033758080e0182418166020380632010718080e218095806602038a2020601980803010b8ce0062a83814020e04d8700e018c8040c60203986020e3218700e0c828040c602038040c033719b60e01828041c602038a852010718080e1900818066
  | 6, 2, 1 => 0x1c038060a378718700e010300c166470391a0a010318620e15028040c602038146f030718700e010702c13602039be520103180803011947800602039180a010318080e05008187260203866020404d8087a05008b01366f038060a010318080e01944041c6020387e61010b98088b0188804076
  | 6, 2, 2 => 0x200c04070b1c180803010f4183c602038760a010718087f01030269660203806330111599e0e01828040c6020087a0c03059808e2050080e0661280c1402060018080e4100818e16021e8060a011618080e05009584760200c046a0b1a58080e01018381660203806e001215808af010182c006
  | 6, 2, 3 => 0x20380652378718088b0101c2c1360202804470e0018080e010300c23602038060a720318080e219480408602038b802030718080e01080181660200c043d0e0598080e0500838406020385861010b98080e25008381660203804790e0598080e01808201661c038060a0138d8700e0500818406
  | 6, 2, 4 => 0x20280406268018080e050087406602038060a120718080e1994804086021181633010218084e1f90c041c602038c252012cd8080e0180838236021385443010318080e30864046864f038060a010318080e01018b01662d8387e0a010718080e05090180660700c1402062698080e72948041c6
  | 6, 2, 5 => 0x20389462010718084e0190c04ab60218404061700180803158081842674838060a010318080e1f828de0c60203804e8060598088b15028044d60222cac0a0101d8080e19008187260203814090601980853010302c0060202804e7030018084973148040c6020387e026a8598700e4f948040c6
  | 6, 2, 6 => 0x20381402091318700e050080c1c60215014020e0019d40e01828040c6020fc68020600194ea601828040c60783806021719d808770190c04ac602028046a031a5808a0018080e16602028040c630018080e48028042d6020387e02060598080e050081812602038040c0b2118080e01828121c6
  | 6, 2, 7 => 0x2038040c768598084e0190c0408602038060a013b18700e25028041c6020385802060598080e010300c746020c8040c098018080e4100818bb602038140203225808031100838006020381402080198080e30b4c0406602280065c0101d8080a7580818006020280407031c18084e2180958066
  | 6, 2, 8 => 0x222d460a010198aa0305008180061c0387e0a013558080e25028040660200ca202060018080e41008381361c22c060a0101d8000401828041751c03806b0050318088b050080e06602038066637831808031900818006020386c0a010718080e01808387461c038140203161808c30103190006
  | 6, 2, 9 => 0x20394602030598080e1b028045860200c146f0e0018080e2b02804ac6020380682010718080e55028040860203868020604d8080e78948040860783814020604d8080e780280406677838060a01071808020e058260063e838060a010719dc0e01828040c602038060a062d58000401808181a5
  | 6, 2, 10 => 0x7838060a0103181c03050083886679038060a010318ae0e0180818166020280407238018080e01031741360203814020e2118088308828041c602038b802038198083b0500818006020381426060198085005008183e61c0387e0a010318088001030721360203806020601587003010302c006
  | 6, 2, 11 => 0x20380602062e9870b907028040c644038060a010718080a0101c0c39602394a402060018080b19808186b602118220a010718085c010300c006020382a02060198080e050088e4d602028040c200018080e0500956136021397e4301031808023c8302c006023cc0602060e58080e4100818596
  | 6, 2, 12 => 0x203814020e3b58080e2a0d0041c60203814020e24d8080e16028041c602028120c098018080e01031501660222c6402038198080e13808180660d83806020605980803050901800602038060a012ad8080e7a028040660200c040c118018080e058cc0408602038c2021711d8080e01854041c6
  | 6, 2, 13 => 0x18838060a010318080e01829ec1c6020380666012158080305008420760203814022284d8080e01829ea0c60222c1402039c98080e05009580660200c14090600180883070d0040c6020380602168598080e29808181e61883814020604d8080e330090a13602039a0020605980802061802c006
  | 6, 2, 14 => 0x62038060a010318080b05008106b6021380602060698080e01828044561c028040c030018080e010302cbe6021e8060a011a98080e1f8c8041c607838320a010318080e0c8cc040c61c028041c098018700e050080e066020381452012ad808460582804ab6021181c34010318080e16148040c6
  | 6, 2, 15 => 0x200c1402269c18087a1f8280458602038046a030598084e0101c0c1660212814020e001808030500820006073e8060a010718080e01bc404f96020380602063e18080e05009ee1c62a8387e0a010718080d05008186b62d83814020604d8080a0101838006020280410098018080e15144040c6
  | 6, 3, 0 => 0x203866020610180882010302600602118160a011158084606828040c60783806020e0598080e7d948040c60202804062c0018360e05008180660222c14022684d8080e010308e166020381452010218080e01bec042e60203854020e0598080301030e80060203904020e1018700e1f80838166
  | 6, 3, 1 => 0x2038040c5d1018080e05340041c60202804600e0018080e1f8080c1660203854020608d8080e4f8d0041c6188380632010318080e010b8ce136020381402030b58083f05009aa006020380661010518080a011a88e006020381402063f18080e010302c5e60d838060a010718080e1a00818406
  | 6, 3, 2 => 0x2054040c098018083f0500818006020380651010218080e01808386d60203806021719d8080e78948040c60203804651e04d8080e01bc4042e62a8380666012158080e0500818fd602038040c030798080e018c8040860200c1402063058080e15028480c60200d0402060018080e0c82804086
  | 6, 3, 3 => 0x2038040c03111808030a8081800618838760a010318707601828040c60203806330483184a0e0500818136021dc1402038198080e010200c1660203814020e2f98087605008180660700c5e0a01031808a001828044d666838060a0103180876050083813602038060a010858080e01808381e6
  | 6, 3, 4 => 0x20386802030718080e198080c1c602038b802040198080a0103126006020b01402060018080e050081040612838060a010318080e018083844600010060a010854080e6182804086020393e52012ad8084e0c90c040c6021d8060a010718080e2b184042e6023f80602060e59680e01828041c6
  | 6, 3, 5 => 0x20380633010418b60e0180838166020a81402039c18080321808190161c0380634010718620e01828480c61c0380633010718080e1fab4040c6020397e32010318080e01c00120c60222c0632011358700e05008184760203882020604d8700e15028041c60200c14020605d8080e05009fe406
  | 6, 3, 6 => 0x20381402239618080e01828120860228c1402030018080e2980818166020381402738198080e018ac040c6020280407031099780e018a4041c61c03806d6010318084e2180818406020381402031358700e1f828040660203832021719d8080e15008187460203a040a010318700e5c028041c6
  | 6, 3, 7 => 0x20381a0a010318082a010302c00600010062b010314360a010302600602208040c200018088b0192c042e667838060a010b58080e1fa08041c61c0380661010b98080e150080e1662b80c1402060018080e1f8d004d5602038c202030b980848050080e06602028040c7b8018088b018cc04076
  | 6, 3, 8 => 0x20380622010718080305090180760d80c1402060018080e308085c5960200c040c0388d8080e2a028041c61880c1402039c18080e11008180661c0395e0a010198080e1f8cc040c602038066101005808a015028040761c038a80a010318080e2b00818166020fc041c0b0018aa7601828041c6
  | 6, 3, 9 => 0x222c54320101d81e0e16028040c602039940a010718aa0e0500818136021388602030718628b018280407602038a2020604d80803050085a00602290160a010218b60e050080c1c60200c564301031809040182804076020380703010318080e1900818136000101a0a010314080e1f80818ba6
  | 6, 3, 10 => 0x80e1502804ac602038a60a010718700e01828de0c62d8381402031618080e1f9980485602038146f060198700e010302c13602028040c5f0018080e019bc5c1c602038146f0e04d81c0305008190562d838940a010718704e0190c041c602038140203af980803010303c006
  | 7, 0, 0 => 0x1c03806660500818e040700c140283831c080e05148040c0438108c0b05008180870200c040c0b00152e0440038140206019c00380700c040c0b30101c0305008102e7020395e61050080ce0450038060a01071c080e0c82886020638101c660500818067000101c03051bc38c040700e0c0206059c080e61828040c4e38101c0a010308e007
  | 7, 0, 1 => 0x1006021e8302cc0002038140206101808800700c14020e3810920e05008181370200d1e0a0103000e04070a8143201031c000407008f20c0b30101c0333028041c7000101c0a0101c8ec0002028046a03001808460700c2a020638101c0a010300c397020380602060583ce0002038760a01031808030500838130038101c033302804857
  | 7, 0, 2 => 0x2039ca031980818e0423138160a01031c0803010300e16003810920e01828040c7000101c030103046c040700c8602060f1c080e2180818060b3811160305008184d70222c1c32010300ce0002039ca52010318080e01828041c1cb810060a01070b00070001014020611c00c040700df60a01031c080e410081813203800080e2e00818066
  | 7, 0, 3 => 0x203a14030500818e0407028040c3384dc080e8480c14020638101c3f0180838167020380602061342ce046180c040c0b001c080e0190c041c0b38101c031500818167000101c030509018c0407420060a01031c088b0700c64020e38101c3f05008180770203806820103080e040727ca40206271c084e0510c040c09b811167a01828041c7
  | 7, 0, 4 => 0x203a1603010302ce04072bc065101031c080e01bc414020638101c6401828041c702038c2020605826e380700c160a01071c087a0700c041c0b3810067f010302c007020387e0a0103080e04458381402061c9c080e0500818401f38101c0a2180818407020395e031900818e040700ca402060e5c080e01808182e33b8101c03308085c007
  | 7, 0, 5 => 0x21201c03308085ce04271e8060a01031c08030500818600038109c0e0c828040c70200c14520107000e040700c0465060f1c00040700c14090630101c9f018cc040c702038060a01030cee0486838060a01031c080e5782804060038101c0386028041c7020393e3f0500838e0423038140203819c080e0119418060b38101c0a010308e167
  | 7, 0, 6 => 0x2118060a0107000e047f038060206059c08770700c040c0b38101c03050080e707000e01c0a0107026c04072bc040c03059c080e01984040c0b3810920e05148040c7021248c0b0500818e040700c04650e059c087601828040c0e3810070e0500818007000100661010b800c0401828040c34001c08460500818060038109c0e018c8040c7
  | 7, 0, 7 => 0x20380661258085ce040700e0c0a01071c080e01828040759b810060a01030007070222c1c0a0101c26e000200c1402351a5800040702804060e30100710050081800702038060a01071aee00022bc1402030018080e2b18414020638101caf0180838167020393e030500956e001c0381402060198080e01828040c87b86c1c0305008186b7
  | 7, 0, 8 => 0x101c4a0500838c042703806020e059c00040700c14020830000803050080e70612838060a0103098e8e1c038060a01071c080e0500818470e3811420305008180070200c1402062cc00e0445828040c09801c080305008380054b8101c03050085c677021381c02060182ce04072bc140206101c08770715814020638101c030500819017
  | 7, 0, 9 => 0x203814430101838e00020381402031618080e5080da6020638101c0305008191270222c060a0103000e040700c140206445c080a010300e060038101c3f05828040c70200c1402062b000e00020380602061d18084e07028040c2038101c0206058260070200c16020605800e000222c14020384d836460700c14020638101c034790c040c7
  | 7, 0, 10 => 0x21fc14020601800e0407028040c09931c700e1f80c14020e3810060a0101c380071c038060a2180838e040706414020619dc080e4f80c1402043811162a0500818077000101c820103026c040700c140235019c084e0182804070338101caf050080c16702038060a0103226e04070fc140203071c700e01a3414020638101c0a010300c4d7
  | 7, 0, 11 => 0x200cfe0a0107000e045222c060a0101dc08460700c040c0f38101c03010302c42702139ca032180818e383d038060a01071c080e30864040c0b3800080206058260060203a160a010300ce0450038060a0101dc0004070fc14026ab0101c61010300c2e702038060a0113438e040700c540a01071c08460700c140216b810f40e050080c1c7
  | 7, 0, 12 => 0x200ccc0a0103000e00020387e0a0103180803011a818160038101c0321948041c70200c040c0b0012ce0424038060206059c080e30828040c0338101d0b01828041c7020380661010b838e040702c140206021c080e01828040c2638101c61050083813702280060a0103000e04270393e5201031c00040700d04020630101c870182804087
  | 7, 0, 13 => 0x21dc1c030500838e0423038060206111c080e01808381633b8108c0e01808101670200cfe520103000e040700cc2021704dc084e4f80c86020638101caf050080c1c70203806610500838e044000c140206001c088b0192c1402063810be0e018081816702038a80a0103038e0002280060a0101d8700e019841402063810ee0e0500818067
  | 7, 0, 14 => 0x203814028b0300ce0427038140203071c088b018c8040c003810920e4f948040c702038c20a01030b2e0423038660206019c080e29828040c0b38101c036d008182e702038064b010302ce00020380615010318080e6d028040c09b811160e018c8040770200c14020645400e040700c040c0b451c088001828040c2138e01caf01828041c7
  | 7, 0, 15 => 0x2118160a010305ce040700e340206059c080e2a00c14020638101c2a0500818707000101c2c0500818c040700db40a01031c704e0700c14020e38108c0e018cc041c70203a320a010300ce04070fc144301031c080e0500818062eb8100643010302c0070200c14020600230e04072a8060206059c080e8b80c040c0b38101c61050080c2e7
  | 7, 1, 0 => 0x200c04650605800e0407008181c0b04dc080e0180838d50b38101c3f050d0040c702038060a01031bae040700c8602062b1c08033f828040c34b81116af01828040770203814020e04c00e040182c14020e001c080e01828041c2eb8101c0305008d4707021e81c3f0500818e0401828040c0046dc00044580c640203b0101c0a0103026e17
  | 7, 1, 1 => 0x2028040c030012ce0424038140206019c080e01828040c8e38109c034790c040c702038c2190500838e0002028041c098018084e4580c140203b8101c0a19008181370222c1c031980818e04070641402060b9cb60e01828041c2c38109c0321808180670222c1c3f0500838e040700c146f06071c080e0500818062138e01c030500818007
  | 7, 1, 2 => 0x21181c612900818e040739414020604dd4e380700c140206380070030500818006024781c0a0103026e0002039460a01019808460700cc2021738101c03010702cc870203814020601c8ee0405008d40c03001c080383028040c0038101d1d0500818067020395e3f0500818e0407398060206059c080e01828041c2138115e03010302c007
  | 7, 1, 3 => 0x20381402060f026e040700ce60206059c080e25828040c0338c41c03050081870702038040c030b82ce040714c060a01031c084e070fc1402063810be0e01828041c7020383a03010302ce042700c040c0b001c080e019988602063810060a011a8380070203806610c8085ce0423038140204019c08030500838004b3810900e01828041c7
  | 7, 1, 4 => 0x203814020604cd2e040700c960a01071c080e018085c1c0b38101c031502804077020387e660500838e3807298060a01071c080a2180818060038101caa05008180670203814020e05826e040700c040c2c059c0004070fc041c0b3010060a0101c38587000101c2a010302cc0407394060a01031c000407208040c2030123c0e01828040c7
  | 7, 1, 5 => 0x20395e030500966e3145838060a01031c080e43828040c09b8107e0305008380070200c14430107000e040700e400a01031c080e5500c14020e38101c0305008183a71c038060a010302ce04018a8140206001c001b0700c14020630101d1701828041c7020381402060b880e0482038060a01031c080a010323e060038101c0370028040c7
  | 7, 1, 6 => 0x101c03050085ac048580c140206001c080330808182e0038101c03010302c6b702038145c010300ce0430828040c09801c088b0700c14020438101c0325948040c70203814020401c0ce040718c060a01031c088b070a86402063810f403050083800702038060a0103242e0002028040c300018080e019840407173810060a0139c18007
  | 7, 1, 7 => 0x200c140235030d2e0407398140206019c08af0500818060038101c641f828041c7020381402060190ae040700c14020608dc00040700c040c0f30108c0e010302c137020380602170710ae043b038060a01031c080e05008388509b8e01c0a01030381370200c86520103000e040721c060a01031c080e5782804070338e01c030500838d57
  | 7, 1, 8 => 0x203807240500818e040700cc2d301031c084e4580c8602063810060a010300e7070213806430103158e00021d8060a010318080e7300c14020e38101c030500819237022bc060a0107000e0450038060a01021c084e070280407033810ee0305008180070203814020604e44e380700c140206215c080e01828040c3ab8101caf5182804067
  | 7, 1, 9 => 0x211806330103000e0407494060a01031c088b05008180709b810060a0103000b171c038060a0103026e0471038060a01031c00040700c040c2230101c73050081806702038067f0103084e040700c320206059c080e01828040c44b8101c4a05008181c7000101c03010202cc0427028040c03001c080e05008184070b8101c0305008200c7
  | 7, 1, 10 => 0x1c038060a01030b0e001c0387e0a010718080e019cc14020e38101c0a010185c1c702038060a4880838e000203814023501980004270280407033000080e198081806602038060a01030f0e0401984140217001c080e0500818062c38109c030500838007020387e110500818e040700c040c0b2a5c080e43828a4020638101c0a01070b0137
  | 7, 1, 11 => 0x2038040c0b04c80e043b80c960a01031c080e01828040816b8108c0e290081816702038060b308085ce04070fc140206355c00040700c68020e30101cc3010302c1370203814020604cb2e00020380633010718080e01828040c9338e01c03050085c1c7020393e031900818e040700818070b04dc080e16028040c33b800080e15028041c6
  | 7, 1, 12 => 0x200c040c0b32000e040700c041c0b0f1c080e4f80818060b38101caf0534c040670200c14020600084e040700ccc020619dc0004070fc14020330101cf001828040c702184320a0103000e040700c140206165c080e05008180635b8101c0339948040c70222d46030500818e040700818060b0f1c084607028040c5db8101c4a01828040c7
  | 7, 1, 13 => 0x1c038060a2900818e040727c06020e059c084801828040c0038101c0387008182e70222c060a0101c5ce040700c140251031c080e0510c040c23b800080e308085c13602038060a01070d6e040700c040c93859c080e019fc040c0b381140030500818077020381402061a026e040728c060206059c08c90700c14020e38101c03010302c407
  | 7, 1, 14 => 0x22a814020604c00e040700e560a01031c080e050081813383811060e01828041c72a838060a010710ae042300c140204001c080e1f828040c2638101c820500818137020393e0a0103080e042f80c140206001c084607028041c09b8101c03010302d2a702038060a0103252e0494038060a01031c080e05008184f2038101c3f018d0041c7
  | 7, 1, 15 => 0x203806611980818e04070fcc20a01071c080e01a0814020638101cf401828040c7000101c540500818c040728414020604dc080e1f828040c1738101c2a30828040c7020381402062cc26e040700c640206019c0803010305c16003810140206058260070203a5803010302ce3823038060a01031c00040702804080330109c030500818697
  | 7, 2, 0 => 0x22901caf050080ce0407028040c5604dc080e01828041c54b800080e01888040c6020381402062ec80e040700c320a01071c091701828040c00381116031900818077021381c43010300ce043b838540a01031c087a01828041c2c38101c0305008187070203814020604ce4e0496838060a01031c088b01b68140203b83c1c0330828040c7
  | 7, 2, 1 => 0x20395e0a218080ce002d838060a010718080e018541402063810060a01071aa00702038060a010325ee040700c1402062b1d78380700c1402063800084e21808180660203814020387026e0497038060a01031c080e01828040c3938101c0a010300c7b7021381c032180838e0407284060a01031c080e01828040c59b8108c0e6180818167
  | 7, 2, 2 => 0x200c14020621400e04074c0060a01031c080e3f828040c0338101ca3050081806702038060a0101c38e0407008181609a71c700e018285202063800084e0190c041c6020380602060e590e0407028041c09901c700e01828040c03b8101cc30500818067020380602030702ce0405008181c09801c084607028a4020e38109c0e0500818477
  | 7, 2, 3 => 0x2038060a0103268e0401828040c004cdc080e019fc14020e38101ca301828041c7000101c530500818c040719814020604dc080e01828041c2038101c2a05008180070203814020601a64e044580c14320101dc080e9880c14020e38101c0a2900818b37020393e0a0101838e040700c860206109c00040718432021730101cc301828041c7
  | 7, 2, 4 => 0x23cc1c030500818e040700c040c170e5c08464582c14020638101c030500a641c70203806610500810e0407028040c1c84dc080e050080e06173810900e0190c040c70203806613300838e04072bc0661010b9c00040700c146f0630101c031980818007022001c0a0103026e380727c060a01071c080e0180818164e38101c3f0500838007
  | 7, 2, 5 => 0x2038067f2900818e0407284320a01031c080e8700818060b3800082a050081800602038060a010326ae000200c8602061098080339828040c0038101402060185c0070203806660500818e040700c046a06059c084e0180818070b38101c0319008187070217c1c032180818e043d00c1402061c1c0004070a8140203b0101c3f0103038167
  | 7, 2, 6 => 0x200c1402060026ee042f838063301031c080e01808d01c0b38101c0305008191570001090032180818c0401828042e0e001c080e2980818161cb8101c43010302c1370001006330103000c040700c1402064d9c080e9600c14020e38108c0e0580818167000107e0a0107000c04270380661010b9c08a40700c040c0b3811160e1900818137
  | 7, 2, 7 => 0x203814d3010300ce040700ccc0a010b9c00042302c040c0b30101c3f01808181670213806612180818e040700c140206461c080e01828040c16b811167a01828040c7021381caf050080ce0445838320a01031c00042f80c86020630101cda050080e06702028040c09800d6e0423038063301021c088b4f80c140203b800080e01970040c6
  | 7, 2, 8 => 0x20387e0a010702ce042803814020604dc080e3200c14020638101c2a05008181670203804650605826e380700c160a01031c080e41028040c203810f40e01808181670200c140206000d6e0401828053806001c08772700c86020638101c3b05008187070222c1c032880818e0445a1c060a0101dc0803010302c3c003800084e01808185d6
  | 7, 2, 9 => 0x222c1c03010702ce0407028040c03271c088b070ec1402063810ee030500818077020380602060202ce0428038060a01031c000407064040c0b30101caf010302c13702038060a0102000e0445838040c03059c08460500818130038101c9f1f828040c71c038060a0101838e040700c14d301071c0803010302c0034b8113e03010302c007
  | 7, 2, 10 => 0x22801c02060182ce04074e8060a01031c08030c828040c0038101c0a011a8180670213814020601c0ce040700c14020e271c00040182804080030109c0e010302c13702038060a01031aee0445838140206101c080e0500818064b38101c03308085c6770203a72030500818e042300c140206001c080e01828480c383800700e0500818136
  | 7, 2, 11 => 0x20396c030500818e040700c680206071c080e01828046a0e38109c03050080e1c70203806330103038e044583806020608dd1c380700c14020638101c0305008181e702039429f2900818e040727ca402062cdc08a407028040c0338101c03050083896702038540a0103038e04070fc14020e215c088b0182804070338e01c3f05008181c7
  | 7, 2, 12 => 0x203814430107026e0423038160a01071c08a40700c14020e38109c032180818427022001c02060182ce040700c040703059c080e8702804060e381014020601c2600700010060a010f418c0002038140203131800040700ce602173000080e25028040c60222c1c030509018e0427038060206059c0803054ec040c0038101c43010300c2e7
  | 7, 2, 13 => 0x22001c03010702ce0405008181320001c080e1f828040c0338101c0301030723c70200c040c0305800e040700ccc020e059c084605148040c0038109c0e2b028040c70203806610103190e040700818060b0e5c080e0190c042e0e3811160e4f948040c7020387e0a0107026e0450038b80206019c000407028040c2cb0101c0a010309a137
  | 7, 2, 14 => 0x203a160a0103026e04070fc14020e161c080e30808182e09b810f40e05008180670203806020e05872e38070fc060a01031c080e01828040c9eb8e01c030510c040c70203814020647c0ce049e038060a01031c08033f808182e0038101c9f050080e067021e81c0a0107026e040700c140204059c087f050081813003800080e010302c406
  | 7, 2, 15 => 0x21e81c030500838e040721c140203819c08490700c040c0b3810060a010308000702038060a0139c18e0407028660206019c080e01984040c4c3810140206018006971c1e81c030500818e0002118160a01071808030500818072138113e0a010300c007020387e030500838e0407028040c1711dc0004070fc68020e301186030500818007
  | 7, 3, 0 => 0x20395e0a0107026e042f80c14020601dc080e01998041c42b800080e19008180660222c1c0a0101838e0407028040c04019c087707028040c09b8101c03050d0041c702038060a1980838e0401828041c001a5c080e01828040c6038101d090180818167020381402328300ce044f80c14020e001c080e8580c140206381090030500818077
  | 7, 3, 1 => 0x21181c330103026e04070fc145201071c080e01828041c22b8e01caf01828040c7021dc1c030500818e044580c1402039c1c00040700c64020e30125803050081800702038060206058cee040700c140204071c00040706414020e3000080e01984046860203814026883026e3845838060a01071c080e0182804650e38101c0319808186b7
  | 7, 3, 2 => 0x21401c0a0103080e040700c140256019c08a00702804060e38101caf050080c4c7001541c030500838c0423398060a01031c080e05008185d09b8101c610500818c670222c1c0301030e8e00020381402061c98080e0182804d10638101c61050085c137021381c0a0107026e04418387e0a01071c080e5780c14020e3810f40e0182804587
  | 7, 3, 3 => 0x1c03806660500838e042700c860206071c080e01c641402063800700e01808381660211816610500818e040700c543201031c00040700c6602043000087a018280458602038cc0a0101838e04072bc1402030b9cb60e01828040c0e3800080e010183816602038060a010327ee040700e7c0a01071c704e0700c14020638108c0e1f828041c7
  | 7, 3, 4 => 0x222c1c3f0500818e04248391e0a01031c0004019fc040c4b30111603010302c0070203806220500818e042700c86020604dc084907028040c033800080e05008384060203814020604c84e04071843202060b9c088b0700c04070b38108c0e0182804ab7020380602063542ce0423038865201031c0803050080c1c003810060a6980818007
  | 7, 3, 5 => 0x21181c0a0102026e040700c66020601dc00044580c04070b3010ee0e0c828040c7020387e0a0101c38e0401828040c4e001c080e15028040c03b810920e01828041c70203806611900818e040700c140206109c080a011a818130038108c0e19948040c702038060a01020d6e042700ce64301031c080a0103026004b3810900e0500818137
  | 7, 3, 6 => 0x203807410500838e040700c040c0b131c084e0182886020e38101c0325808182e702038960a0103026e0407008182e0b04dc080e1f828041c2038101c735f828040c7000101c9f2900838c0407028040c0319dc080e8702804070338107e0a010303800702500060a0103000e0424038060a01031c084e0510c040c033810ee0e018c8040c7
  | 7, 3, 7 => 0x21d8060a010710ae04271e8060a01071c0004070fc040c0b30101c610c828042e70200c8602060b800e040700cc202060f1c08460700c140222b800080e43828040660202886020604c00e04072a814020604dc080e01828041c33b8101ca10182804b3702290060a0103000e0407184040c03059c090e0500818060038109c0305008184d7
  | 7, 3, 8 => 0x200c14430103084e0401828041c001c1c080e0880c14020e3812860e01828040c702038065201030cee001c0381402030718083f01828040c003810f40e018280407702038c20a0103080e040180818161c801c080e01984041c0b38110003010302c0070203814020601a1ee04070fccc0a01031c700e5300c14020638101c030500819427
  | 7, 3, 9 => 0x22bc14020604c00e04072a81402061adc080e01828040803b8101c0a010310a1370222c14020601800e040700db40206059c700e01828040c6ab810060a1980818007021181c0a2900810e0423138064301031c088b0702804070338101c028b0300c1670222c1c030500958e040700c640206001c087a01828040c0038101c190500818007
  | 7, 3, 10 => 0x22801c0a0101c0ce042302c140206059c700e01a3414020e38101c02060182c00700011160a0101c0cc000200c6402060018088b01828041c003810060a0103010007020387e0b0500838e0002064140206001808480700c64020638101c9f30948040c702038c83f0500818e0401828046506001c080e73028040c09b8101c9f01984042e7
  | 7, 3, 11 => 0x2038060a01161aae042328c060a01031c080e258641402063800080e29008189c60203814020601898e040700ce602060b9c08a0050081806003800080e0101c0c16602038e60a0103026e040700c041c0b001c088b070a8040c0b38101c03050081945702038060a0107190e0407028041c09931c084e0500818130038101c030500839447
  | 7, 3, 12 => 0xe01c3f0500818c0407184140203071c080e0182804980e38101c1905008181670203806730500818e0401828040703001c00045002804070330101c0305008384c702038060a010328ce04400380602060e5c084e01828040c0038101c0a010b83813700010040c0305800c000203866020604d8080e05008185809b8101c0a0103080007
  | 7, 3, 13 => 0x2118160a0103038e0002028040c200018080e2980c040c0b38111603150280407702038060a010b838e00020380634010318080e1f8d0040c0e38001e0e01828040c6000101c031980818c380700cc20a01071c080333028041c003800080e1f828041c602038a80a010710ae380700c1402060b9c00040180838160030101c03050080c4d7
  | 7, 3, 14 => 0x20393e020605826e00022a81402062a5808460702c66020638101c9f2900818007022901c031980818e040700cc202030b9c080e05008181335b8000880018081839602038040c0b04c9ee0407394060206059c08030500819490038101c03050081937702038040c0b0f026e0452038540a01031c080e01d2014020e38101c03a38cc040c7
  | 7, 3, 15 => 0x2038320a0103038e048500c140206001c080e01984040c3438109c0325828040c7020387e0a2180838e040700c040c0b529c080e01828040c35b811160e0500818be7020380602060589ee040700cc25201071c080e01808183a0b38101c2a0510c040c7000101c030500956c042480c140206001c080e6d028040c03381116030500818697
  | 7, 4, 0 => 0x101c0a0102026c0407008181609aedc08774580c140203b812980e01828040c7021e81c3f0500838e0407028040c0b101c00042302c66020630101c5401828041c7000113e520103000c040700c040c0b1a5c080e018c8040c0e38101c3f018d0040c702038060a0107296e040727c060206059c088b01984140203b8101c036d028041c7
  | 7, 4, 1 => 0x200cc2020605800e040700ce63201031c700e01828041c0038101c036d148040c70203806020605846e0018838060a01031800040700ccc0242b010060a68008180070203806320103026e00020381402560198080e050080c1c0039541c0305008181c7020390e03010302ce04070fc143401071c0803050081867003811060e01828040c7
  | 7, 4, 2 => 0x101c03050088ac040700c041c42859c700e01808181c0b38101c03198081808702038145201030d6e043d00c140206161c088b07028040c23b8108c0b05008186b7000101c030500810c00020385432010318088b070a814020e38101c02060183816702039be030500818e04070fcc20a01031c084e0710c040c09b8101c03051bc38857
  | 7, 4, 3 => 0x203806020e05826e002b838060a010718080e72828040c0338109ce601828040c702038060a1900838e000213886020604d8080e0182804076aba9c700e01828041c70203814020607080e001c00c14020e001808460702c1402043811480e0182804087020395e031980818e000202804060e0018080e578fc14020e38101c0a1900818067
  | 7, 4, 4 => 0x203814020e04c9ee0407394060a01071c080e51828040c09b8101c034780818167020394203308085ce04070b0c20a01031c080e0182886020438109c0e018cc040c70200c040c2e85800e04270387e0a01071c005b0700c1402063010060a01031aa00702038060a01030f6e040730c14020604dc084e070a814020638101c033310c041c7
  | 7, 4, 5 => 0x2038062201030e0e040702804060e059c080305008d406003810060a01032260070203876030500818e040727c14020e04dc080e01828040ca6b8101c0301070b0167000101c020611c2cc044580c040c03859c080e019fc040c173800080e05148040860203814020601878e0401828040c00445c00042302c14020430101c7f0500818137
  | 7, 4, 6 => 0x2038060a010709ee380700c14020e059c084e0700c140255b810060a010319000702038060a1980810e040700c14020e0f1c080e05008180634b8101c03011e418167020393e520103038e04074c4060a01031c080e01b8014020e3811160e01984042e7020393ee62900818e04072855e0a01019c080e01984140259b8101c0a0103264137
  | 7, 4, 7 => 0x222c1caf050080ce040721c140206019c080e3082804070338101c033082804ac70200c040c0b00084e040700c14020e1a5c080e01d3814020638108c0e018c8040c7000111603050089ac0424b98060a01031c080e01984cc020638e01c9f01828040c70200c14022687000e04070fc140206001c080e01828040c93b8101c0390028041c7
  | 7, 4, 8 => 0x20390e030500838e04072bc060a01021c08033f828040c4b3811160e01888040c70218414020601800e040700c04a206059c08030500818980038108c0e01944040c7021dc1c030500958e0407028041c09aedc080305008184c0038101d500500818137021241c031980818e040700e9e0a01031c080e01828040c9538101402060b826007
  | 7, 4, 9 => 0x2038070e010302ce045228c060a01031c088b0182804070b3810920e0182804ab702038060a0107176e0423038040c03059c080e01d40140206381006610500838007022801c0a010200ce0427038140256019c080e050080c1c42b8e01c0a010300c1c7020380652010702ce00020fc140206001808760700c14020e3800080e018085c676
  | 7, 4, 10 => 0x101caf010182cc04a9038060a01031c00043b00c14020e30108c0e61828040c70203814d30103026e042303806020e059c08e207028040c0338101c0a0103027517020393e0a2900838e0427038060a01021c1e0e01828040c33b800080e01808ca3c60200c040c0385872e040700c140252831c700e01828041c42b8101cbf0510c040c7
  | 7, 4, 11 => 0x1c038060a010300ce0445838040c0b04dc080e01828040ca8b8101c3f08828041c7020387e0a010302ce0401b68140206001c084e5780c86020638004a0e01828040c61c038060a0107026e045500c040c0b001c080330948040c0038101c030500838897021181c0a0103080e040700c64020601dc080e0180818163838101c190500818077
  | 7, 4, 12 => 0x20387e0a01071aae0445838540a0101dc080e010300e060b38101c030103158167021241c030500810e00020381402238718088b0182804070e38101c0a01030269c71c038060a01070b0e040700d1e0a01071c080e01828120c35b8101c0a0101838587020380652010710ae0445828040c03819c080e5080c040c0b38101c030103166167
  | 7, 4, 13 => 0x203aa8030500818e044580c14020384dc088b0715814020638101c0305008189c70001014020381800c040700c04070e059c080ea980c14020638101c032180818c870222c540a0103000e0407028046a0604dc084e05008180709b8101c4a01828041c702038160a01030d6e040730c040c03059c080e25028041c2c38101c0a0103026967
  | 7, 4, 14 => 0x11162a050080ec04070fc140206071c080e21808182e09b8100602060702c00702038060a01194cee040700de20a01021c080ea000c14020638101c0a010300e40702038060a01018b0e0423038060a04831c080e1f828040c42b8101d0e010300c2e7000101c0a010189ac045203814020604dc080e6180c041c0b3811400a010300e067
  | 7, 4, 15 => 0x200c040c0b04c00e040700818161c84dc08a40700c1402063810924e0190c040c71c038060a2900838e0002038c202030b980803050c8040c0038101c0305008206b700010160a01030d6c0407028040c031a1c08a00700c040c0b3811000e010302c1370203807470500818e0407554060a01031c084e01828040c03b800080e2980818166
  | 7, 5, 0 => 0x2028040c0993c00e047280c140206001c080e01cac14020e38101c030500818ab702038070e0500838e040700c055606059c00040702c14020430101c0305008d01c7021181c0a0101838e040700ccc0206059c080e01828040c5bb8101c3f05008181370213946030500818e040700c046506321c080e0500818131f3811e60e0180818167
  | 7, 5, 1 => 0x203814330103026e04050081813001a5c089f0500818130038101c030500819577128395e030500818e04070fc140206161c080e15028040c173811540a010300c007022801c032e00818e0407028040c031c1c080e4f948040c03b8e08c0e01828041c70203814520103138e040700c163201031c087a07028040c09b8101c0a0101c0c167
  | 7, 5, 2 => 0x222c060a290080ee040702804650604dc087a0700c14020638115403050083800702038060a01070e0e0496838060a01071c080e50828040c033810060a0103078007020381402062cc0ce0423038060a01041c080e30828040c23b8101402060182c007000101c540500838c04070fc060a01031c080e1f828042e0e3800080e1f8d0040c6
  | 7, 5, 3 => 0x101cc30103190c040500818135d801c080e05009fe0c09b8101c0333008188570222c1c0a010300ce040754c063201031c080e0182804087cb8101c0a01031580670203942030500838e0002029a002060018080e0182804b30e3800080e19008181360222c1c0a0107026e0407028040c0404dc08a42302c1402063810060a010702c007
  | 7, 5, 4 => 0x20387e0a2900818e040700c140206115c080e8580cc2021738100652010302c0070203858030500818e00020380632010318080e4f80da602063811160e01828041c702038060a0103010e0407028040703071c080e0182804ac0e3af0700e01828041c70221c060a0103000e040700c16020e059c08464580c140203b8e1160e01828040c7
  | 7, 5, 5 => 0x101c020e05826c042302c143301031c08460180818160038113e0a29008180070200c14020e21400e3801828040c0e001c00550700c1402063011480e018c8040c70220c1c3f0500818e00020380651010318080e01854040c35b8e01c03050a4041c702028040c0307000e0401828040c5d801c700e0182804070e38101c0305009fe0c7
  | 7, 5, 6 => 0x401c90140206001c080e33028041c09b810ee0e01984042e72b838060a0103038e040700c043d06059c08a40700ca2020638108c0e1f828040c7
  | 8, 0, 0 => 0x2038060a010300e2e8021dd160e01828040c800010920e01828040c70222c1c0330828040c8021381c030510c040c8020393e0305008181c8020393ee601828040c800000080e050081840602039420330828040c800010060a010300c007000101c0333028041c7020395e030510c040c800000080e0180838166000101c03050080e0670222c1c0315028040c800000080e010300c166
  | 8, 0, 1 => 0x88b0182804076021181c9f01828040c802038060b05008182e8000111603050081800700011160e018280407700000700e01828041c60222c1c03050081800802038060a010300c1c800000080e050080c1c6021381caf01828040c80203806da0500818078000101c033080818167000101c030500818677000109c030510c040c702038060a010300c16800000080e4f948040c6
  | 8, 0, 2 => 0x101c0a010300c00702038060a010302c3980222c1c0305008181c8000101c036d028040c7000101c0330948040c7020390e030500818078020393e030500818078000101c0330828041c700000080e1f828040c6000000803010302c0060222c1c030500818168000101c610500818067000101c0305008184c7000101c0a010305c137000101c03010302c007021249c0e01828040c8
  | 8, 0, 3 => 0x101ce501828040c7021381c0305008182e8000101c03010302c1370000008030500838006000101c03050c8040c702038066605008181c8020395e0305008182e8021dc1c0330828040c800000080a010300c006000101c03010303816702038060a010300e06800000080e050080e066020395e0305008184c8000101c03050083800700011160e15028040c70222c1c030500818138
  | 8, 0, 4 => 0x1006610500818007000101c032900818167000101c8701828040c7000101c0a0103026bb702039ca030510c040c8000101c030500818697020380661050081800802119160e01828040c8000101c030500838167000101c0305008184f7000101c0305008183c7020393e0305008189c8000101c0a010300c167000101c9f05008181370222c1c0305148040c8000101c0a01030264f7
  | 8, 0, 5 => 0x101c03010300e167020393eaf01828040c8000101c03050083858700000080e050081847600011160305008180770203806610500818168000101c03050083813702038066125828040c80222c1c030500818078000108c0e0180818167000101c9f05148040c7000101c030500838857000e01c0305008181c7020393e030510c040c8000101c0a010300c1c7000101c030500818bb7
  | 8, 0, 6 => 0x101c03050081870700000080e5782804066021241c9f01828040c8000108c0e01828041c70222c1c0305828040c802038060a010302c0080203806610500818138000101c0387028040c700000080e01984042e6000101c030500818687000108c0e0500818067000101c0305148041c702038066105008181c8021381c9f01828040c802038060a2180818068000101cc30180818167
  | 8, 0, 7 => 0x10060a010303800702038060a010302600802291160e01828040c8000101c03050080e1c702038066105148040c8000101c0a010300e067000101c030500818ac7021381c0347828040c802038060a0103038008000101c030580818167021381c030500818068000101ca101828040c7000101c030500818b3700011160e050081813700010060a010302c0070001154030500818007
  | 8, 0, 8 => 0x20380661050081807802038060a010302c138000101c03218081816702038060a290081800800011160e018c8040c70203942af01828040c802038060a0103038168000101c03050081839700011000e01828040c7000101c0333028040c70203806610c828040c800010060a01030260070222c1c030510c040c800011400e01828040c7021181c0330828040c800000080e010302c136
  | 8, 0, 9 => 0x700e01828040c6000101c0383028040c702038060a0103038138000101caf018081816700000080e0500838136000108c03050081800702038060a0103000a98000101c03011941816702139160e01828040c8021381c030500818ac802038060a0103038858020393e0305008182e800010060a2900818007000101c0305828041c7021181c0305008180080222c1caf01828040c8
  | 8, 0, 10 => 0x101c0330808182e7000101c61050081813700010f40e01828041c700010067f050081800702038060a29008181c8000101c3f01828041c7000101c0305008184d7000101c030510c041c700010060a010300e00702038060a010300c2e802038060b30828040c8000101c0a2180818067021181c030500818168000109c0e018081816702038060a010303858800010060a0103000a97
  | 8, 0, 11 => 0x2038060a010300e1c8000101c0a010302600700010060b0500818007000101c0305008185d7000101c0330828042e7000109c0e01828041c70203806610510c040c8000108c0e018cc040c7000109c0e0500818067000101caf01828041c700010ee0e01828040c702038060a010300e168000101caf0500818067021181c0305008181c8000101c0321948040c7000101d0b01828040c7
  | 8, 0, 12 => 0x21381c0330828040c8000108c0e018280408700010be0e01828040c700010060a011a81800700010060a010300096700010900e01828040c702038060b0500818168020395e0330828040c8000101c03010302cc87000101c030500818427000101c610c828040c700000080a01030260060222c1c0305008182e802038060a010300e138021181c0305008186b802038060a0103000968
  | 8, 0, 13 => 0x101c030500818857021381c0305008180080222c1c03050c8040c8000101c0a0103038137000101c030500838d57020395e030500818008021181c03050081807802038060b05008181c800010060a218081800702038060a2900818078000101caa01828040c7000101d1701828040c7000101c0325828040c7021dc9c0e01828040c8000101c03010305c167000101c0a010302c137
  | 8, 0, 14 => 0x20387e0305008181c800000080e018cc040c602038060a21808181c8000101c03050081858700000080e1f828041c60222c1c9f01828040c800000080e15028040c6000101c0339828040c7000101c0a010300c2e7000109c03050081800702039429f01828040c8020393e030500818b38021381c030500818428000101ce601828040c70203806610500818678000115e030500818007
  | 8, 0, 15 => 0x80e018280408602038066105008182e8021381c0305008181c80222c1c0305008180680203a160305008182e8020395e0305008181c8000108c0e0500818137000101c9f0180818167000101c0305008186b7000101c03010302c3c7021381c0305008181680203806730510c040c802038060a2180818138021e81c0305008181c8020395e030500818168000101c03050085c1c7
  | 8, 1, 0 => 0x2038060a010305c008000101c033f828040c7000101ca301828040c7000101c030500818407000101c9f0500818067000101cc301828040c7021181c03050cc040c800000084e0190c040c6000101c0a0103026407000101c03010300c167000108c0e05148040c7021181c030510c040c8000101c0a010300e137021381c030500818138000109c0e0190c040c7022908c0e01828040c8
  | 8, 1, 1 => 0x20393e0330828040c8000101c03050080c1c7000101c030534c040c7020395e03050081807802038060a0103038d58021189c0e01828040c802038060a010302cc8800010060a010305c007000101d2c01828040c7021201c0305008182e8021381c0305148040c8021181caf01828040c80222c1c030500818708000101c030500819327000101c9f01828041c7021181c030500818088
  | 8, 1, 2 => 0x2038060a010305c138000101c0321808182e7000101c0a2180818137000108c0e05828040c700011480e01828040c7000101d0e050081806702038060a010305c1c8000101c0305008d40c7000109c030500818077000101c3f05008181c7000101c030500818967000101c0305008189c7021381c03050081807800011160e0180818167020395ea301828040c8021248c0e01828040c8
  | 8, 1, 3 => 0x101c0305008ca0c7000101caf050081813700011160e0500818067021381c0305828040c8000101c03050cc040c700010060a0103000697000113e03050081800700010f40e01828040c700000084605828040c6020395e030534c040c8000101c3f01828040c7000101c03010302c397020380661050081806802038060a0103000698020393e03050081800800011000e0180818167
  | 8, 1, 4 => 0x21181c0305008182e8022901caf01828040c802038060a010300c008020393e03050081816800011400e0500818067000109c0e050081813702038060a010302c3c800000080e018c8040c600011160e01828041c7000101c03050081808700000080e0c828040c6
  | 9, 0, 0 => 0x21181c030500818e040700c145201031c080e01828040c09b8101c0305008181c702038060a010302ce000200c1402060018080e01828040c0038101c0330828040c7000101c030500838c0002038140206019800040700c040c0b3011160e01828040c702038060a010300ce040727c060a01031c080e01828040c1738109c0e01828040c7
  | 9, 0, 1 => 0x101caf01828040c702038060a2180818e000203814020604d8080e0182c14020638101c030500818077
  | 10, 0, 0 => 0x80e01828040c6
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0x7cec4000007007c40ee0294700150d0e0ffffff8000000f83f807f40ff0ad686655ada802948f8e9e1e1d003fff8000bff
  | 0, 1 => 0xffffff8101011ffc0007fff400f8007fff4040f00077f7ceceeef800007f40400d6b0786af2f0cad687fd5ada8f0007007cecee0
  | 0, 2 => 0xffc77f0313aee294f87950d0f3d6b07feaf2f0fd6b707161e1e207c07f80bf00f07c700fc53ee1ffc0007f5340000077ffceceef
  | 0, 3 => 0xd6bf87eaf25f3294f80150d0f0f940007f4d400fff8808313111ffffff800000f297078150db0cd037007e40fe0d6b0786a52f0c
  | 0, 4 => 0xd6b8ffeaf2f1fad78ffd5adb9fffffff8013001ad78e6d5adb91294707150d0e2d6b8f8eaf2f1d003880fcec5112947007d4dee0
  | 0, 5 => 0xd6b77f021210000007868e0e0cfff8ff831311ff97f80ff41ff1d68f87eaf24f3f807007f40ee0d6b078021210000077f68e0e0c
  | 0, 6 => 0x7007c40ee0ffc7007f53ee0d17007ea4df03d6b0006a52f00d6b0006af2f00d680786af2e0cffffff800011107c7007c53ee0
  | 0, 7 => 0xffff80ff53ff100000000ac0002940007ded400000707140c0e2f83f80ff40ff10007077cec4e2294000150d000ffffff8313111
  | 0, 8 => 0xfff8ff83bf11fffff807fffff0fff8800313110294fff950d0ffd680006af2400000f8780000f3d6b0786afef0c00007f00ac00e
  | 0, 9 => 0x7c00000bf000fff0787ffff0cffffff8313bff07c0008013001d680007efe400ffff807f53ff0fffff87fffffcffc0787fffe0c
  | 0, 10 => 0xffffff8300110f837007f40fe0ffffff8212100febf807f52ff0f97f807f4dff0d030006a40f00d6b0786af2f0cffc07f7fff40e
  | 0, 11 => 0xfff0007ffff0006807f80b200f297fff950dbffd680006af2e00ffffff8313000ad6867d5ada8306807f00be00effc0000313000
  | 0, 12 => 0x2948808101011fff8f8ebf3f1d294ffffdedefffffff8fff3ffdfe87787ff2eecd6b0006a52f00d6b77f7efefee003f807c40ff0
  | 0, 13 => 0xfff86657bfb80f83f807f4cff0294fff95ad0ff07ffff8013bff00007f800000f003ffffcecfff00077f0000aeeffff87971f1f3
  | 0, 14 => 0xfff77f7ffffeefff0007fff500003f8780001f3297f87950d1f3d6877f7efeeee07c07f00bf00efff8fefffff9d0038808000111
  | 0, 15 => 0xd6bfffeaf2ffffd786657adb80ffffff8313100ffffff801300f0038ff800011ffff880ffff511280f807d40ef02978808101111
  | 1, 0 => 0xf83f807fecff00000007dedeffd6b000021210001407f80ad00fffff80ffffff1d6b07f6afef0e294f80fd41ef1ffcf87ffff4f3
  | 1, 1 => 0xf830007f40f00ffffffff53ff1f83f800300110ffff807f53ff0ffc77f7fffeeeffffff8000003fff0000313100ffc77f0313000
  | 1, 2 => 0xf83f80ff40ff10030780000b0cad68e6d5ada91febf807f52ff000007f80ac00f2fc07f95bf00fd6b0006af2500ffffffff53fff
  | 1, 3 => 0xfebff87ff2ffcffffff8313110003f80fc40ff1014007800d003d6bfff8212bff0000007cecfffd6b078eaf2f0d0000006840e00
  | 1, 4 => 0xffffffffff511ffc0000313000000ffffceceffffffff7fffffef800007fec40029477f7dedeeefebfff7ffeffeffc7007fffee0
  | 1, 5 => 0xf83fff7fecffef83fffffecfffd6b0006af2f000000787cece0c0007787ceceecf83fffff40fff003f800000bf00007007c4cee0
  | 1, 6 => 0x7c07f801300ffebf807ffeff0000799a84047fffffff83121100007787ce0eecffc07f03bf00e0000780000a0cfff87e57bfb80
  | 1, 7 => 0xd007007e40ee007f8ff80bf11f0000007cffeefffffffebf3f1d06807800b200c294f8095010f1ffff807f53ff0f83f806b40f10
  | 1, 8 => 0x6807f00be00e2fc8ff81bf01f0007006840ee0ffffff800011ff97f87ff4dff3fff8878313113000fff8000aff01407f800d00f
  | 1, 9 => 0xffffff831311f0037007c40fe0ffff800313110fff0007fff50000077f7c40ee0d6b7007e52fe0fff8807fff510280f8015000f0
  | 1, 10 => 0xfeb8800312110d6b0786a52f00f838800300110ffffff8113011d030786ae0f0cfff880031311006877f7cfeeeed03f806a40ff0
  | 1, 11 => 0xfebff87ffeffcffffff8001001ffff8783131f3297fff950d1ffffffff8200100d6b0787efef0c07c0000013000ffffff8101111
  | 1, 12 => 0x377f7cecfeefe80007ff2400febf807ff2ff0ad687f55ada8e00077f7cec400fff7787ffffec00007800a000cfff880eb53f11
  | 1, 13 => 0xffffff8212000ffffff8000011d7f07f82bf10f00077ffceceefd037006a40fe0ffffff8000001ffffff800000e2807007d40ee0
  | 1, 14 => 0xffc07f83bf00fffe86657bfa80ad6866d5ada81f830787fecf0cffc7077fff4e2ffffff8013111d6b7787efefecf83ff87fecffc
  | 1, 15 => 0x7c77f7cffeeeffcf807fff4f0d6b07f02be10e07c07f00bf00ed6b7007efefe0f83fff030011000000068e0e00294f87150d0f2
  | 2, 0 => 0x1477ffcedeefd0377f7eecfee00077f000000effc7787fffeecd6b07f6af2f0ef97f80ff41ff1000fff80000fffff87ffffff8f
  | 2, 1 => 0x294887810d013d6b7787ef2fecfff77f7ffffeef838807f40510f83ff87fe0ffcf83ff87f40ffcf83f877f4cff2f83f87ff40ff3
  | 2, 2 => 0xfeb0787ff2f0c294f87fd4def300077f68e0eee00070014000e000077f7c40eee294f8781010f3003ff80000bfcd6bff86af2ffc
  | 2, 3 => 0x3ffffc40fffffc0787fff40cd680007ef240000077f140caee0007000000ae0f80f807f404f0d687007ef2ee000377f0000bee
  | 2, 4 => 0x7077c4cee2000007000c002f83f807fe0ff0d6b77f6af2fee014f87800d0f306800000b20002fc8808113011fff880ebf3511
  | 2, 5 => 0x7cece00ffc000ffff401fff8f8fffff1df8077f7feceeefff0786bf3f0c280f87150c0f200007f000000effffff7fffffe
  | 2, 6 => 0x3fff0000bfe00000080000010008808000011fff887831f1130030000000b0000000068e0400fff880ff53511f800787fe0e0c
  | 2, 7 => 0x78000003feb8f86bf2f1c07c007801f003ffc880ffff411d030786a40f0cfebfff7ffeffefe877f7ffeeee003fff7cecffe
  | 2, 8 => 0xd6b77f7efefee00070700000e20140008001001d680000212000fff0787ffff0c0000787ce0e0cffc0006bf3400f83fff7f40ffe
  | 2, 9 => 0xd030007eecf00d7f078eaf3f0d0007007ce0ee0fffff87fffffcd030000200100000000140c00000307868e0f0cf838806b40f10
  | 2, 10 => 0x7f8808013111280fff7decefefeb77f7ffefeefeb0787ffef0cfebff87ff2ffcffc007ffff40307c07800bf00cd7f0786afff0c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe704557cfc04ae03f2a7c00fe439cd879f0f0d3fffffff088880f83faa7f00ff4a529665088880def2f8e3f3f3d003b2a0000fa4
  | 0, 1 => 0xfffffff38b891ffc4d5ffff05bf804807f00050e73f7f7cfcfeef804807f00050c6327860f0f2ca529665088880e73f7f7cfcfee
  | 0, 2 => 0x18fbaa8303fb539cd879f0f0d3c6327860f0f2c210d071c0c0c207c05580ff00be0ff2afc03fe5f8c480ff03051e73f7f7cfcfee
  | 0, 3 => 0xc6095260f008839cd879f0f0d3f9c485ff0f05318c0808303011fffffff08888039f6ad9f0ff77e03f2a7c00fe4c032286000f24
  | 0, 4 => 0xc6327860f0f2ca529665088880fffffff08b881a52966508888039cd879f0f0d3c6327860f0f2ce704557cfc04af9ffafff0fff7
  | 0, 5 => 0xe73f7f7088880c6327860f0f2c18c0808303011f8ffaaff03ff5c6095260f0088f83faa7f00ff4c632786080800e73f7f70f8fac
  | 0, 6 => 0xe73f7f7c88fe4f8ffaaff03ff5c1f22de00ff27c032286000f24c6327860f0f2cc6327860f0f2cfffffff088880e0ff2afc03fe5
  | 0, 7 => 0xf8ffaaff03ff507005500fc00affc4d5ffff05b210d071c0c0c2f83faa7f00ff4e70d577cfc0ca39c4859f0f053fffffff38b891
  | 0, 8 => 0x1fc0d583ff01bfffffffffffff18c080830301139cd879f0f0d3c6005060f00080009020000080c7327d60fcf2e07005500fc00a
  | 0, 9 => 0x7c05580ff00bfff6fdfffff7f18fbaa8303fb500c0008003001e704557cfc04af8ffaaff03ff5ffffffffffffffff6fdfffff7f
  | 0, 10 => 0xfffffff388890f83faa7f00ff4fffffff088880f83faa7f00ff4f9ffafff0fff7c032286000f24c6327860f0f2cffc4d5ffff05b
  | 0, 11 => 0xfff6fdfffff7f06005000f000839ffaf9f0fff7c6327860f0f2cfffffff38b891a52966508888007005500fc00a18c0808303011
  | 0, 12 => 0x18c0808303011def2f8e3f3f3dffffffffffffffefffafff3ffdfe3ffa7ff0ffcc032286000f24e73f7f7cfcfeee03f2a7c00fe4
  | 0, 13 => 0xa529665088880f93faf7f0cff63fcdd79fff0db00fb2a8003fa50000000000000e73f7f7cfcfee003b2a0000fa439cd879f0f0d3
  | 0, 14 => 0xfffffffffffffffc4d5ffff05b000902000008039cd879f0f0d3e73f7f7cfcfee07c05580ff00be73b7e70f8fac0000000000000
  | 0, 15 => 0xc63b7a60f0faca529665088880fffffff38b891fffffff08b8810000000000000ffc4d5ffff05bf83faa7f00ff418c0808303011
  | 1, 0 => 0xff3fff7ffcffe0000000f7777f000000000000007c05580ff00bfffffffffffffc7327d60fcf2ef8ffaaff03ff5ffcdd7ffff0db
  | 1, 1 => 0xf836a87f00f74ffffffff8bff5f83faa7300890f8ffaaff03ff5ffffffffffffffffffff08888018c0808303011fffffff38b891
  | 1, 2 => 0xf83faa7f00ff40032280000f24a529665088880f83faa7f00ff407005500fc00a3fc4d59fff05bc6005060f0008f8ffaaff03ff5
  | 1, 3 => 0xfe3ffa7ff0ffcfffffff38b891e03f2a7c00fe401c005800f003003b2a0000fa40000000c7476ec6327860f0f2cc032286000f24
  | 1, 4 => 0xffffffffff8dbffc4d5f38b011e73f7f7cfcfeefffffffffffffff04d57ffc05afffffffffffffff3fff7ffcffefffffffffffff
  | 1, 5 => 0xff3fff7ffcffeff3fff7ffcffec6327860f0f2ce7367d7cfcf6ee73f7f7cfcfeef83faa7f00ff4003b2a0000fa4e13f2f7c0cfe6
  | 1, 6 => 0xc0008003001ff3fff7ffcffe5ad699af7777ffffffff388890e63f7a7cf0fec1fc0d583ff01b0032280000f24e73b7e7088880
  | 1, 7 => 0xe03f2a7c00fe407c05580ff00b0000000c7776ffffffff3fbfbd06005000f000838cd829f030d1ffffffff8bff5f83faa7300fb4
  | 1, 8 => 0x7005500fc00a1fc0d583ff01bc03b2a6000fa4fffffff088880f9ffafff0fff718c0808303011003b2a0000fa401c005800f003
  | 1, 9 => 0xfffffff38b891e03f2a7c00fe4fffffff38b891ffc4d5ffff05be73f7f7c88fe4e03f2a7c00fe4ffc4d5ffff05b380d821f000d0
  | 1, 10 => 0x1800800300010c632786080f241800800300010fffffff38b891c6327860f0f2c18c0808303011e73f7f7cfcfeec03b2a6000fa4
  | 1, 11 => 0xff3fff7ffcffefffffff08b88118c982830309139cd879f0f0d3fffffff088880e7367d7cfcf6e00c0008003001fffffff38b891
  | 1, 12 => 0xe73f7f7cfcfeefe04d07ff0058fe3ffa7ff0ffca529665088880e73f7f7cfc8cafffffffffffff06005000f0008d8f2a8e303f35
  | 1, 13 => 0xfffffff088880fffffff08888007c05580ff00be73f7f7cfcfeec03b2a6000fa4fffffff088880fffffff088880f83faa7f00ff4
  | 1, 14 => 0x1fc0d583ff01ba529665088880a529665088880ff36fd7ffcf7effcdd7ffff0dbfffffff08b881e73f7f7cfcfeeff3fff7ffcffe
  | 1, 15 => 0xe7ff7ffcfffefffcdd7ffff0db07005500fc00a07c05580ff00be73f7f7cfcfeeff3fff7388890c6327860f0f2c39cd879f0f0d3
  | 2, 0 => 0xe7ff7ffcfffefe73f7f7cfcfeee73f7f7088880fffffffffffffc6327860f0f2cf8ffaaff03ff50009020000080e73b7e70f8fac
  | 2, 1 => 0x19c085830f013e63f7a7cf0fecffffffffffffff804807f00050fe3ffa7ff0ffcf83faa7f00ff4f93faf7f0cff6f83faa7f00ff4
  | 2, 2 => 0xfe36f87ff0f7cf9ffafff0fff7c63b7a60f0fac200d021c000c0e03f2a7c00fe418c9828303091003b2a0000fa4c63b7a60f0fac
  | 2, 3 => 0xe03f2a7c00fe4ffc4d5ffff05be604507cf0048213f2f1c0cfe6003b2a0000fa4f80d827f000d0e63f7a7cf0fec003b2a0000fa4
  | 2, 4 => 0xe13f2f7c0cfe6010005000c002fe3ffa7ff0ffcc63b7a60f0fac01c907800f08306005000f000818c0808303011dec0d0e3f3019
  | 2, 5 => 0xe7367d7cfcf6effc4d5ffff05bfff6fdfffff7fff3fff7ffcffedef2f8e3f3f3d390d871f0c0d20000000000000fffffffffffff
  | 2, 6 => 0x3b2a0000fa40000000000000000000000000019c085830f0130032280000f24c6005060f0008f8c480ff03051fe36f87ff0f7c
  | 2, 7 => 0xde32f863f0f3c01c005800f003ffc4d5ffff05bc032286000f24ff3fff7ffcffeff3fff7ffcffee73f7f7cfcfee
  | 2, 8 => 0xe73f7f7cfcfee000902000008000c00080030010000000000000fff6fdfffff7fe636787cf0f6cdec0d0e3f3019f83faa7f00ff4
  | 2, 9 => 0xe7367d7cfcf6ec6f278e0f3f2de63f7a7cf0fecfffffffffffff00000000000002104051c0c042c6327860f0f2cd832a86300f34
  | 2, 10 => 0xc0008003001ff3fff7ffcffeff3fff7ffcffeff36fd7ffcf7efe3ffa7ff0ffcffc4d5ffff05b07c05580ff00bc7f27de0fff2f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 344 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 344 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 344 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 344 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 12 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 1000003 zs)
def CN : Nat → Nat
  | 5 => 72
  | 6 => 1592
  | 7 => 3149
  | 8 => 772
  | 9 => 25
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xe5c355a5e2ee1b1ee18ef61fe0d074eedefdf714dc838605daedbd10dab64b1dd8863943d6a5244cd28f0fd0cdbb0711cc6024cac69812f8c2afd646c09cb7e9bddcb501bc969ce4b95140b3b6805eedb66de038b487daaab1c7d7c2afd4fe8fab320009aaecd96ea82cd686a0265a228ab5955a87f592727fb076467df34223799c10917770dc5d757252806a0097cb6870f60e67e1741d6584ec315ca234665bb9e9785a6aea964f92a79f4c62452b49c953b746244d8e44bb0c1b4142e6383ca179a53608406031e8048f30a7b4d3308c9c662f940eb12ba855462b9307bd26f19b2a2483c807211a59d9122931700b5bc3a906ba571602474759022f670d
  | 5, 1 => 0xfc7f3587fa4cf6f6f772fd9aec9a9c06ec9768deec5502c7eb0eeaaae6cf570c
  | 6, 0 => 0xb036f560aecc25a0ab39e0c0ab0e0920ab06ae40a5765770a5511d80a26f45e09efe32f09e4994209e2c7b709b3e6a309a2d5ba09a0ecc4098998450981581a08cf8c15078973f80765c70a06b9d000068d98ed06787ab306474b7a062aae28061fddf405d37c5305ce064905cb665b05240b2b0520d8030506b13c04d748bf04cefeba04c4721704ae5f620494d1240491d8d90484e6160472a2d404230a3d03db5681035eaa2003052d4d02ffbbf002f3929f02e41be102d371b9029d497002919693028cc1480287532002685d6c0230ba7c0208e01101c222a001bea86c014bfb120146a92b01334fa800fa73b300b3fa35001dfd3800163a28000d31ce
  | 6, 1 => 0x159c7a3a155d2b4f1550bb90150d65d71494c19c1460ac131453272c144b6c2014283c7814182ab413786cfa1331f975132972df130d0f0f123f8b671229be4a1203d81d11ffc56c11a927b4119b2c8b118b539f115f3bfd1120e32e111b8e7b10d94f5610c33ca110b7998d107e11981073d0d510470fe11037e77c10293e2110094f49100734be0fcd7f160f83114b0f7d24840f73875f0f6b31110f2520370f10d64f0f00edfe0eefca1c0ed6edb60e8b39710e8806490e78f8e80e5ac4850e0e82790dfc37d70df1d2da0ded80ad0dd6ffdf0db2e1030d90d5990d6d11850cc68ed90cb51b660bbfd5fe0bbdfb110b8f86230b7f77a60b5cdd190b0d3fb5
  | 6, 2 => 0x1f63d6f41f47d50d1f42a8181f3e501e1f2eb2d31f1a31421eebbccc1e8110381e5a37701e3d74641e3a413c1e18b55c1e1612271e0bed131e04c7c11ddba19e1daff8c81d8a8d6b1d3cc4221cccfab11c69ae7b1bc305f11b9889921b93184b1b808b841b6ed47a1b52c7bd1ae49f901ac177701abd75411ab86c741aacf85c1a1912d41a0355a51a00227d1a0016111999ae831971836c19550f6e18f91f4218eb4cb418c0029c1892456218732721185ddb341852d5f917b22171179a99c61782cbb21764266517528604173d78f217345c6d171db2e016d48fe0168cc0331683e08f166cd1ad164eb512164b1ae615fae31215ef918815cf790415aac1f0
  | 6, 3 => 0x273b321a27119d2226f11ef926ef1a1326e9763426c1b75c265c624e265b100f262df0132617b9e025fd237b25f506ec25d91c9c25c89b73259182e0257b80062561d5d825340fd1251ed8ec251c5f7024e7d7f624e5087524dc061f24d1136824c3f7b8249fa8972493047f2470abea245892df24536db0244b7e792437e4c423be60f4239b23b9237e8ff7235d1ddc235735ea233704d223317c97232ad6b3230ddf06227848d721f5ec8021b028b0217e5aea21761c6d216a6a1b21445ee92114b3c820f4b89c20d8219a20bf4622207882e32067b4452060bf0d2060495f204031ab203aa557201eed42201e42741fd6d2d91fc68de41fa5274a1f938f1a
  | 6, 4 => 0x307e53f530684aef2fb000f82f940eb12f1d0eb72e8e2c452e6b0e6a2e69e8db2e0041b92df76ebf2ddd4e492dc71d6b2dc43d572dc3ea432d9ef2542d268e2a2d1ab32a2d18bb9c2cfb646b2cda45042ccd915b2cc8c2e32cc5d7ef2cb655192cb5d52f2cadb95c2c79f6fb2c6fb8852c678b8d2c3272e62c00bda52bf71a122bf3b3c12bf189832bc48da22b9297432b5aa06b2b00fec22b009a0b2af3cda22a664ce22a6433112a606f812a529cf32a3134472a30286d2a2851fa29d830d829918c9f295c46432952a3b1293ad4bf2933496b291b1b9b28e3f46428e1d7f028dae85928cf8c0e28bcccd328215c8927ad92cd278723d527716cf727623351
  | 6, 5 => 0x3a6a89c23a1efef639d6ab9639cd352b39b733363999a845397a120a3916868b38f4145e38dab52e38d82c0e38d1358138ccbc9e38c98976388b178638705b5a3854e6e0382cc2343812b3c837eef6a537d4632937aaf56837a5cafb37a0a31337949d11375eeb7f36a415c136a042a6369d02fc3653ad47363cf23e362e6c1535da11ed35c4da8f35bf82ac35921b4e354bcddb350d413934c617bb34afa4ad3498ccd634982fde344d4a813441a10233ea1fb733bf3bfd33875034333e22f53321935f32c2ca12327c04073272b66d3267f3dc3243810f31f1485031dea7ee31a1f59631968011316e43e4316deb9130eedda130e71dd630d6cf9430a01e97
  | 6, 6 => 0x43717c0e436e48e6430c52c242af51a64278399942540e5f4251cf7d422db0a141f5464041cd6b8c41c00da041a6f88d417ed625417ba2fd4156a74740ffcea740e7c4ea409e0cca407b070440751c934071e96b4059253d403f16fd401d60fe400d5ce73ffcfcfd3fda5e1d3fbfb9933f880f533f79ec2c3f7292e13f6791f83f428b5c3f2be7403f1d81693ef2282e3ecb92ad3e91a1f93e7515e93e5ea32f3e49f14f3de476cf3dd7ee213dca8bc53d417b8f3d2693313d235efa3c9cca3f3c8ca0973c5762c03c4ecb713bb54d983bb3dc9e3bb1d7b83ba028733b9f314d3b9edbdf3b8f83093b8430303b7ad45e3b715a933afbeeac3af8bb843a89dedd
  | 6, 7 => 0x4e7967f14e4955bd4d483ab24d223e214d1e741e4d094a224c9ecfa14c893f454c7179304c53f43c4bf7cd804bee650a4bd081994bce11fb4bc63ca14b8e10ed4b5f59084b16a4394b00f8844a9d90f64a75b2b04a386fd34a2d9b4d49dec13049cadcca49883575497a62e7491cecc44914ed684907f352490454d248dd59764818a4574775cac0475efdd847465e8c4722fb9146df735446d5634a46b7b913469ebc1c46925423467a950a464a843146379ab74634678f462e32704615fc2945df235f45da0b9b45d2129c45698c6e4558a3ff4532692b451c4c894504cd3344cbfafc44afac17447c75ac44404b2043e4b64d43cc02c3439461f0438e79fe
  | 6, 8 => 0x598612e75944406b593f3351593e5879593db571591e2761590f59db58f99ae358d7908558d69fca58a5d93858a424cc5849b1f457fa725757f47f78578d385e5730228a572b817856b58c01567c9b305622b5285621c7e655fc1ea3552d96255529caa75515eead54f3528154f2274d54d9e52c54b574f554996bd6545df8895438923253f8f8ad53dd1cca53a27b7c535c967f535c7b585358d773534bab2c53299fc25290e1c5528b89a951f1c0b351dc6cd251d939aa51a83e085195b4665171eb4650e28cb350c08c8d50a899ff508dbc345086826a50858c835084d1a85075e8b4506f877b4ffb5b224fe8c65d4fa0f6574f6503814eee07244eb74dc5
  | 6, 9 => 0x65bb01416573f396657250f36569ad3f6548d69564f44f6a64cc512664b2fb6b6479a6ca64778f346473daf663b6511b63ad1fb96367346763495851634396d662ea5e86624eae1c6228410461fdce426164fdf0613712bb60eca47860df670160ac197360791aa9606ecde86054a512604d6f715fd489415f8cc7f05f7eae245f6ae21f5f421bdc5f1dc4595f02d6c15efd55025eeb12565edf02af5ea8757b5e9027c05d92aea65d55b5495cf3d8af5cd40e535c9091685c6b55b05c46dd3c5c42329e5c301a875c258a5c5c082c2d5bec3c955be4460a5be1002d5b743ae65ad6efa85acc2b045a8a24195a51d4335a33c8a35a258a485a0defaa59e95e50
  | 6, 10 => 0x6fcc1c526fbdce256f04ae7b6ec3e55b6ebfd2426eac1bf56e7c9fe66dff303c6d48506c6d25f2416cfb33406cfb168d6cf18b7b6cf16a396cea42e26cde98126c8fbcef6c5246e36c2d9e266c1b72b16bcccf0e6bc555016babfd1e6b99d0446b969d1c6b8cf5246b363c9c6b015f116ad213f76ab6c3aa6a80a21f6a65e5016a628b306a2bcea869efa64e69e8e2a9694396056935723c69167c3869149d8a6908b5ee68b5e7c2689dd7fd6897f028686173c8684fe86b68386f9c6811130067c32b7667aad9476789182567683053673c657f66f9b36966eefd2766d1cff16684fb6d6681c84566733e62665720d366114faf65e46c2c65daee4865d5acf0
  | 6, 11 => 0x7997c8e57985d6c0798597877974f985796c4fd579469def7930def7790de3de78f375517880717277d0e95a77cd9bff77ad5d347794a34f77534385774f7ffb771c813176e8ad8776e6aa6076870e25767015de7604838d75d1380075922ace7560563d750ca97374efec3174ecb90974e6cc8c74e0b64574ce84a674c7c11a74b2b53c744f5cf0743f4e6b7402b3047400e17973f60c1273e5415a73ac1d0c73a8e9e473a4829773990be273985107733861f2732ec79972c0b62372b12c3772af9ec6729b54ba7283ecce7273bd8c7214928e71eae9a771df821c71cb80d6713bfc1e70d2325e70be005070a457417089fe637088b835700e6f1570067c4c
  | 6, 12 => 0x83779a378373d4f7836e65a5831477b1830ffac182e19f2b82da45b882cbe03382bf5d5a82bd355d82a8e51a829140e3827c069d827bf4f6826e92e781bc641e81b93edb81b0216a8175337c81565a3481467b97812fa48b81141a4c806934a8800dab4a7ffa3df67ff365ba7fc73f2c7fc40c047fbc80e57fa6171d7f5ebca67f5380ba7edfb98f7ede26117ec47c057e910d7c7e7e49597e6e4b8b7e6985e27e3ef2157dffc6e67d5dbd097d43eb207d2d673a7cc7d57c7c9edba27c8412f07c31a6c07c2d17457c21f1df7bc12e2a7b7d55bf7b7a83587b3efcf07b1fcf337b198bba7b0e33bc7b0375117a9ae1747a276daf79d3739d79c8cafe799e7081
  | 6, 13 => 0x8f0d32f88ef67c6a8ee0bd728ebdc2598e3e3ee38db3066f8d9ceff58d60697d8d5d36558d43fd798d325aa18cd2495a8c7afedc8c64e23a8c4f1c0c8c2f83d28c0efcce8bfe69ad8badb4328af16e288ad1003e8ac708988a9e9d698a9c97848a78d6f28a54e8738a0fd009897ada19894ccc9589384b048916c17488e68fef8885d052887abacb886ab2e48836cf1e8812b04287fbc2d087dd4d6f87c67aca878f60978775899c86fc05cc86f97b0d86c09f1886aa82768684f52f86830c6b86395d6c86230da6860cf10485f2455585ba70bf858cbf40858771f58570e17f85633fe785005c2184d6a4b184c13bac83e463cd83a1646f839e63e5839dee37
  | 6, 14 => 0x99383b7c99189dbb987deffc9869395e984e2a2b984aa5f2981afcb59804e01397f8dbdc97e5372d97e2040597bd0c1697a408de978a8adc9755a3299744a7ec96a9758596951f5d9685d69096789de0965fe76d965eefd0962b449b95e01c8b95dec2d895c96ee295a13aa59599442e9573ea7f94d2a758948f980a946ad507946277ff94466bbc93f97dc293a5efc793a3fb7c9380efa29369e9be934b1bf392eda5d092ab01a09277b3f79262cc9d91a9e479918dc995913e367c9130ac20911fa867910b610690f5446490be1237907f1b9c907929d1905bcfcb905ab251904b4e16901b3d3d8faac4a78fa7f2408f8d46918f411d858f24d8008f2188db
  | 6, 15 => 0xa4d1ccc3a4cad831a4b6f420a3b8e61da3b3eb61a35c4ae3a34ef7c3a32c0e2fa30d14d0a2e2391ca2cf2a96a2c5b42ba2bb0073a2970723a286f8a6a251a9d5a214c0b5a20fdb64a1f3f114a1f39b24a181f56ca15c5291a153cd07a0e55594a0a86dc4a088d91aa04d543ca0479eac9fe419569fcc92cc9facb92c9fac6e1a9f95cce19f7410a19f2ab8949f1edd109f1595269ec5889e9e862e019e678d9d9e5fb5d79e19015e9de4a0779ddacbc39dbb07ff9d914bd69d4b83ee9d234bd09c5a60f19c2e0de09bbccf7f9bb499d39ba223d09ba150549b7483079b55b6219b3ab9259b2b96c19b1448d49ae36fd39ad726ee9a9a7496999442489967f5a5
  | 6, 16 => 0xaf919914af786199af633363af613e62af47c131aedb0580aed47391aeb45127ae99a581ae006725adfa3df1add43409adcb761cadb4be8eada82b17ad7614abad460ca3ad3b2e0ead211326acb242f0ac8b1308ac69fb0eac66c7e6ac4bca63ac30318dac2f5658ac14e6d7abda50bcabd66099ab794d5dab57ae45ab4ae1e7aafe4cacaa8d1993aa8c2c87aa7fedfaaa714429aa333540a9d881f4a9d3dc69a99fa824a86010f8a85ae01ba7a7755aa7473587a730bf21a7164d2ea6f7e32ca6e89580a6d06d21a6b596b6a6a522dfa66ce533a65a8713a65a51baa5fa8936a58f7455a55d25cca54fe1c0a54d174fa54585dfa52b7942a4e49d65a4d5ba61
  | 6, 17 => 0xb8851d2eb881ea06b87d9d6db8676f7fb85240c9b8339c7cb808249db802bbe0b7e530efb7e3b1d0b7b4e4b0b798fb46b76f3545b75dd711b7004531b6f6d63bb6ebb2abb6b89eb8b6a75907b641c954b601c922b5ec2bbdb5afc5f1b574e0acb5248e56b520365cb51d9327b50d1e94b509eb6cb4deeb95b4a0fdefb4994de8b4774168b44c0aafb4304bf4b3f97784b3db3f90b3d47bb1b3860aadb34c3481b30df38ab30bdd1ab29b952cb29a10b1b2007252b1ba44c5b1b70cc9b1b4795cb164784eb142a51ab0ea97a0b0b58e49b0b06de5b0a54901b0528151b042a39baffeaf2aaff8255daff552f6afe53be3afe208bbafe1fc4fafcde24aaf9a10f8
  | 6, 18 => 0xc22123d7c2188c19c216a661c21488d2c1d1d854c1655cb2c0e7f55fc0dfb1d8c0ae2b27c047986ec04255bfc040ceeac03c0b02c034f8dfc033ab9dc01a6beabfe6e556bfe3b22ebf6c3dc6bf1b04b3bf054e47becfb811bebd7215be504572be09cfdcbdf322f6bd9daeb0bd8f790bbd690a13bd46275dbd2f4bb4bce09d9cbca7c1a7bc81e543bc7bfd51bc76926ebc6551f4bc55157fbc4bbadbbc0a3035bbf9a01ebbd89468bb9a857fbb96d374bb74a46fbb61a98abadea64fbad4ebd2bad20b4cbad1b8aaba8e9a26ba59d5e6ba4b6f21b9ed828db9db0bb3b9adf551b97e0b83b97d50a8b97d09f7b95ff56cb93b9321b8e46308b8d56787b8b81bf8
  | 6, 19 => 0xcbc66a2ecb8ef259cb7c5a66caef2777cac964becac6bcfdcab9c9e7c9e52378c9a6e267c98b1e0bc96f74dcc94b020fc903799dc8ec6498c8c68f3dc8a4b050c8a33669c88cfed5c8587351c849ef2cc77e799bc75d6897c72ba420c7230cbcc71fd994c6f7757ec6f55b3dc6f28395c6f00df2c6ecdacac6c90414c6604c60c64e3449c614fed9c6025fccc5f8fcf2c5c1536ac5aa8682c59abd35c59a7805c591e736c5284014c5020ae4c4bc47afc48dc5a5c46fedf5c46cb9e6c4647972c44bcf19c445374cc425c4eac402e56bc39c5879c38b1449c3841284c36f0c8dc32215d5c30f78bac3066eaac2fb34c1c2c71469c2bc2b42c263f510c262216b
  | 6, 20 => 0xd7c8836ad787d75bd77faebcd70bad55d6e1b4e5d68f9053d640cf6cd6022edbd5dc0b8ad5ac24c0d59390a9d55bd26ad54644a6d529f395d5261d26d5200a3fd4dbd535d4c7f8bbd46d5090d40023edd3c65d0dd3837895d34a9f1bd3273873d2e86986d2ba0bd0d2b609ead2af8eb7d2ab378ed2970409d281ddd4d256895ed255c955d215306fd197949cd19733d6d1922af3d18872e3d0915824d08d2951d0819725d0753a95d02f6971cff1c4fccfd1550ccfbff197cf920d58cf286636cf1a93a8cef02630ced1152dce91f4b8ce6acff3ce31c881ce021f44cde2c543cdab7a6bcd936d59cd229d74ccb626e1cca59eb9cc465ac6cc359385cc1ed87c
  | 6, 21 => 0xe0c43fe0e0b1cc58e0ad12fde08fb675e081e3e7e051affee04956ece00e4b36dff8b8b7dff010e3dfbfa1a1dfacc308df57ffe0df06fc25defed302def0c9b0deec13c7dea85005de6c049dde69a00cde573092de4eb7aede0af551dde6f454ddc703a6dd2e5816dcf2da4bdce6a45fdcd4d867dccfb80fdc9cb945dc5868d8dc4700d4dc311a29dc0cd5c5dbc20525dbabe883db911cccdb5bee73db346becdaf3c0b3daf22cc7dadc1a12daa6d1f7da85f213da50c4edda2c88d7da24960ed9fe294ad9e5ba22d9cab15ed99beebcd98c64d0d9796ed8d9422865d931c3bed8efcb27d8ddec04d8b64d25d89ab9a8d85333d2d833b5bbd8311286d7cb3ac5
  | 6, 22 => 0xecdec276ecdce2cdecc9e3f9ec97723fec868b4dec82f43bec75e615ec5e816eec464875ec13cae4ec0958e1eb7b14cfeb7473f6eb657989eb5c033beb5283f6eb4dbe4deb37a202eb0bb0e5eae90756eabb54c0ea799c7eea7926d0ea77c689e9efb04ae99862c5e93abdb1e9335710e930f57ee8fdd351e8d56838e8c8b015e8a4d68ce84e6638e7724c5ce71664cae6cbfa9de6c5ee1ae6828bece669cff2e633742ee6304106e60eb420e603eaa5e5df47ece5813387e546e9bfe4e993efe4bd7339e3c7e9f0e3a650a1e37d6aa0e35c8d11e35959e9e355d51ee3480290e242d37de21ecb00e2091c68e1d04b48e1b5f039e1b2bd11e19ca0c6e13ed0d4
  | 6, 23 => 0xf76420a1f74c7f41f718f8f9f6e66eccf6c14d3ff6886c31f6862f24f63acd4cf626e815f61c836ff6066724f6018e79f5b66f7ff5aa8368f5737ddcf55d613af519777cf4b6daa0f4aab76df46edb69f3fbb70ff3d5007bf37d2702f345730af3379b87f3232883f322e0c2f31fad9af2faf1aaf2fab561f2ac7c89f2a30965f298d48df2627cd8f2342142f1fb6731f1e4948cf1cec297f1aa1b52f1630eddf1605e33f15bc6fef1540f8bf15169ccf1149f4bf0cbcf60f0c89c38f046cd84eff1fa0defcbff69efcb4242ef95ed17ef5ecc82ef4bf0afef276a44eef4be73eeb88608ee50c235edf8db21edda3c5cedd73e65ed48dd92ecf45b25eced6af5
  | 6, 24 => 0xfffef875fffa23befff6e5b5ff86e216ff0c8096fefa7457feea9c2cfed45d4afeadb1ccfea348b1fe6ec710fe4bec24fe02fd28fe013469fd9f0964fcf63b7ffcf37446fcdc9626fcbc484dfcbaaed6fca39169fc8facecfc505795fbf94939fbe01f81fb84f26bfb6bb000fb5bed20fb2970dbfb25869ffb16914efb135e26fafe3badfa9cc59bfa973edafa880901fa812860fa639d74f9d332d0f9c8de69f9c60c02f9c3a8e4f99352aff96b57ddf9562f1cf94c4dcdf9491aa5f9270f3bf9187a3df9093864f907aeb8f8d55994f8b18f57f7efcb01f7b8fae3f7a94333
  | 7, 0 => 0x5e7c0fc05dae94105d583c305cc00970598ea4f05755d1305590c66053b580f05326296051f5dc10519a7a30506492a04de3cba04d6d93004b8df7304b6c63c04ade8d204931125047078c9044953d004430eef0434f89304128928040201b803ffc62103f5d27503c6cafb03c2e942038c83d90386429e037d4830035a89b9033a37e00321a25302f29326028d7fe70278fe4402669c5e024641890243ebaf02402a81022f20ca022ad7e00222f9d5021b54c5020737c801cba3d401b46610019d90a6017763c6014e537001126cc300d43fb000c78f4700c6653000b358a70088ae17006a6b2f005c1ef8002e01eb002b24b3002a8089002a6043001ed4a4
  | 7, 1 => 0xc528d270c3f38f10c3c0b460c32da770c2693fa0c1fdf430c0ace360b821dc90b4fd19b0b3d70130b33509d0b2eb7570b122d8a0ae2e5ff0ac687860ab4da9b0ab06ae40a9f7f4c0a9238d00a5181820a29b78609f9c8da09f279f209e7e7dd09ae65c809aa260f099f7102098fad67097050d8093cf6d2092013a409013afc08ef869608dc7c7b08a0711d0889a5ba0877516a08572d25084ac07b083b7bbc08123458080b01b407eb8bf307e57c6a0792a37a07670137074be8100718acba071542fc06ee3f1b06e8b03d06d9525906d7978a0695c2d1068ce9a4068733a206787ab306509fbd064c614706474b7a061c73e70610549a06032c7a05fe5132
  | 7, 2 => 0x10e9e38210deca7c10c33ca110a2a7b61091924110812174107e847710607fb9105a2ecf1054841a1052bd4b104c87691006bdbd10065c4d1002afd00fd255030fade5b40f9a72bb0f92099a0f8c42860f7dd02b0f7b3f8e0f79a0070f6b31110f6508990f1f0a080efab75b0ef8f9200ef054240ee1a9790ede10cc0ed48b220ec3cd190e7d41b40e791e080e68e1d60e4a42ea0e470fc20e3768370e31901f0df79dcd0dd7307d0dd6b6e40dbd7f980dac3e9a0daa3f170da693750d9bf9500d8ca62f0d8b41dd0d84d5430d6e5ce70d6d11850d6d0fc20d3eb0860d3e747a0d33586a0d1c783f0cfd41c20cef07920cecf4670ce3cded0ca0d1d60c5dafb4
  | 7, 3 => 0x16a5bc5f1695b400168a3f6f16896db3166294c11652c79416202fb215ef918815de48a415caff8e15a54448159cf6ac156e348e15690c1f152d863414f41e6a148ff4c2148e6121148c896d14891691146f4315146ba58e145c39d2145b70d31455a1ff144772a7144550e81414f78c13fda06b13e3913013e2c8be13e13a6e13c420c613c34c8f13a3e081138b0b7a1379219c136822381349eea4133c6005131664b91304e0e512f4411212d6d80312d1c16312ccdc66127b7e2e12609164123cfacb1228b4f212285033121ac0c811f4134711ec5af611da165411a93903119effb6119aa9cb1191f01d117c5d7a114123f5113f3cb1113868ac10f6720d
  | 7, 4 => 0x1c8a27df1c47ce271c444fe31c360a2d1c2df5101c283ddd1c1c2ada1bfb84191be566f21b929bdb1b8f739a1b7956f81b68a0f51b42b1e41b15da0a1b09b83a1af6fda61ae7e5f81ad83a871ad72cb01ab702c01a9df5041a8e1b351a61f3671a5e7d251a3236d91a2a75d41a27102b1a00227d19ac6a8c19a999ec19985f4b19967b5b198ab186195533b91940aaeb193f2056192d26ab191e2f8e18f91f4218e928e118e64e5b18c9954118b3384f186521b918586aa41850077318429d7418415b6a183ff810182a597f17f9ad8717f439e317e34daa17d2d85017cdda6417ccedfc17b37e4f179367c81787f8a1177a9d78176426651720bce916e8401d
  | 7, 5 => 0x22d1663722ba5b7222ba349222b3fd14229ca812229650be222e0da8222df85922046ec72203f3602201cb922200bccb21ff740b21ebaa24219bb426219a7eaa2161822d2158c68b214df22c21294e632117958220d6d5762093630c20793e862065f90a20642d792060495f205d3b1d20375ddf1fd7bd591fbfc7921f980f8e1f949af51f7848221f5da1921f4d10341ed460011ecde4e61eb4c0321e9b5fa41e98b1c71e89ae6f1e7aa22f1e76d5dc1e4b19101e423eee1e3971411e2dc8651e0c44391de052241dd4b4591dc421431dbd1c4f1db2443b1dae04a11da6ef341d9d65981d9823f71d75c3bf1d6562861d324ba51cfbc68b1cae49981ca3537c
  | 7, 6 => 0x28196f202803c9a527c1683127ba17d327a69084279403b82787c0872743f17c272b49f826e41b2f26dd447026da4a5a26d745422699c1fd2687e3d126539a37265322a22646fe2226451b6f2642aadd26380c40263521b226270c9c2623335d2619c7132617b9e02603e19a25d6a7eb25bd323e25aca1272592be312586011c2580b782257c4a5b257b59c62561d5d82553a9e0253d2c41252c79432517ff28250bd1c524e071db24d55a2a24c3bf1a24bfac9a2498d676248deea12473ab94246efac4245f5d4424256c172406c30a2400c39223d96bee23c376c423a70eef239b6a6a237ca80a236b2dcd235d3d202336da2a232d937723027cca22d2abdf
  | 7, 7 => 0x2d055b192cedc8f82ce52e2b2cc9c0bf2c981e982c7d50622c797ad32c73f4b02c5e431c2beb4d7c2bd5adf22bc165582b8ad0c92b48ca822b35cf262b3046b52b2aacc32b1e192d2afdcb9a2aec1eaf2ad072d22ab6dc9b2a98e5d42a938c8a2a815de32a80367c2a7e801c2a606f812a42c8d42a40fe1c2a2e64482a10060b2a0bb78c2a0a02e52a0611072a01aaa429f52f6329ecd1b829c793d129c4d60729c0470029a3631929974c922991a9be2965411d29548a7f295487ef29218d52290a304c2900136728dc24e828d7b53128cf8c0e28cc44c128bcccd328a41d8f288dc1682886b73b287ebdea2872bfd0284245c82827e99e281a8c0b281a77ef
  | 7, 8 => 0x31e80a8131dd470431d45e1c31d1fb8131cd494931ac9cb5315328293149691531293573312717d130e71dd630d9ebca30b97a4830b86588308accb2306e2d2c3054e35c305344f8304ad190300471bd3002afe32ff5e1442fdf6d2c2fcd78d82fc197af2fb2694f2fb000f82fabd6802fa6255b2f82e3d82f47a2632f4659d62f3dbfe62f35acc52f2b71822f1554e02f08f5352f04ba652ef40b3a2ee471a82ee1ef002ec57e372ea025ea2e9aea272e8e2c452e7f9a302e74bcbc2e6316ca2e5eb9fd2e3e02242e0618322ded640f2dd117902dcc46a32dc3ea432dae1c0f2da0e3fc2d8c52e62d7db8df2d719f9f2d53bc532d40bd452d2c46482d268e2a
  | 7, 9 => 0x3671a46b3668c219365431f13653ad47364ee59936434187362f3a7a361b843035f195b135ea576235e483f035d9275d35d43ac035a5f93c3556bd4b354d8b9b354bcddb3544149234d76d8934c5a53534a8d18934a48024349e2a69349367f2348aa16a34871feb347ce367346dfa8d346797383414ac6833fa90a333f16ed133ed367a33e73b1f33e0298a33c0695633b521453384d9eb33798ac13370000c33691bd1336545d23359ed5a333c4f60331b7b14331a3d1c330e1c173305828b32ebed7732e9b47432c8ce8c32c2ca1232ae04ce32adf21a32909ea2327887f8326862e2325ff906324cc7773247e7813230a3dd321ff64a320dc10c31f1902b
  | 7, 10 => 0x3b6da3573b5cad463b5c7fa23b58b9bc3b1af2463b07b9423aee46d43ae65d413abd831c3a74ed063a620cc53a494ac33a47448e3a4375273a288cc939e3c55239c76a3239c1f59a39a096ac39867cbf3981c82e3945cef13933af11392f979e3915867638fe1df738e1615738d7d57738a6b1fd38919e57388d58c63880bbec387a2ad03879e18838419a99383b272638367c6d3830f19b3813a48c380a045c37fa629237ea4f8437d5595737c9942d37bf77f137aaf568379b889f3799c9ca3796eb6c378e5cdb377aa12b377350a2376449123763eca2373da22a36fe374436fade9836faa3d636eebd8f36d7a2e736d7a02536cd95ce3699d8d536979f0f
  | 7, 11 => 0x40a7f851409fdf8e409d8ea5409bfd2a407b14334061b8be4059253d4034da113fe6b3ad3faca8863fac9d623f7b3c743f6f3bfc3f4436e83f39d2fc3f2faa393f1033cb3ef0c7403ed5d6e03ed2a3b83ec8be073eae19f03ea334a33e9ff3e53e9fbb353e8793ac3e6e17343e650c793e60a6713e4190b83e3e2fce3e229e4b3e22672d3e1ed45c3e11161f3e0bf86d3e0a7d053dfb65573df818c53df224433dd9c0e53dc9eade3d9679433d9591df3d8eb3e33d88c68e3d5e093e3d2023213d0993d03ceeca123cecbe2f3cc33c2c3cac0c263ca91d533c60bb8e3c536eee3c47e6d73c1cab063c1bf11f3bfec2b53bc6b7ae3b90129a3b87870d3b7ad45e
  | 7, 12 => 0x462408a1460d9ca5460bd06345f4765245ee702a45e83e9e45dfce3245ca024545b7fb9645b7ac424565181645502ba945353136452ac1f5451b1c024513ca4c44df378844db4f5744d4ac17447728f244611d734456494644500465443207e543fc083743f46fa543e4dce743cc207243b0ca61439f4821439ba5a6438d6fbc4373c8be436bd9da433cd803432a8b8f4329086e43277ceb43258c6743039ace42fd9bc342e3b17442da3fb142cd94d242c913ea42b5ce4342a79402429e351d428bad50428ab5b942714d94426b710c426b06104254fd59423b27d641cbf2d741bd82b141b34aa4417a52f6413f093d4126cd624125757c40d8e64a40adaa15
  | 7, 13 => 0x4b84193b4b7168014b2ba62c4b2812be4b043d514acb2cbf4ab578cf4aa76ad44aa3620b4a9f13534a7e9ffa4a7583b04a6d6b524a6d2f4d4a5918424a5887cd4a43b6a54a4146f94a36b13349f7a82d49f0c3cf49cadcca49c6bfd449aa6f1e49a1a94a499937a14971837a496eee084961b2d149568259495492ea4925d4f8491368fc490e26d748f04eba48d1ef0c48d02b6748bdfa9248ae5d4748887cd4485fb2d1485a481d483f35684822c46d48161c62480fd7814800546647d8f4aa47ce41d147b8106147a6f9a94794e5b94792959247875c42478290474722fb91471883e64705cd0c46d4b32a46a68bd74689ca45466844034645cc1f46438f2b
  | 7, 14 => 0x50ef325250ef0f5450e6fc6a50a8b18c50a57140509e254f50948faa5090647c508a890c50864b9d503d271f503bb5d15039f3f74fee39f64fb023164f8f778e4f88b2c14f71d4154f6503814f62b5964f3ff3214f31d25e4f1bb5bc4f13cc294ef016cd4ed94bcb4ec5597d4e9346a74e6ea55b4e6207364e5f01624e5924bd4e05b19f4df4d91a4debfb204de0d0164dda53ab4dcefda64daa2d064da47d144d8e30d04d7b248f4d73eee04d661c524d63f87f4d3c9f2d4d241f5d4d21b6cf4ce3a7e64cc105bd4ca5291d4ca4ab114c817a664c7921554c76823a4c68960e4c50f49f4c49b7504c4113744c40ffbb4c31ed644c27d17a4bb947a14ba0bf8a
  | 7, 15 => 0x55727c17554c07d2553f26c1550eb19d54fe4e1154e98f7d54e0c8a854cafd8d54bf30c754b82ef454b4277b54946af7548ecd2a54828233547916e7545df86b54418ff0543a97305431900e5413d08053fce3d253fc1d2153f7ad6a53f2cf3853dc483553d9f36153d1747753c1177853bc301e53bbd6e853b8936c53a772d153a278155371a5d053520f635342f5d05319750853162f42530345c8530012a052c5053652c29925527475975249abd05244edb15242af55523ea7d05228d43f522874aa5221bed252064a1952034d6951efcdd751cc898151b635765193bebe51933dd5518b782651769629512b70bd511ae7f25113b6f85108b81d51050840
  | 7, 16 => 0x5a7ab93b5a7290185a5fd0dd5a496dec5a40727c5a21c1f45a21302d5a012c3959feae4659fbf21b59e0666559d7155959d6b70d59d4f53359d0df66595e213d59347af758c3789158ac4b1f58a3fa5158958aad5883b82e587d734d585cf5f25849b1f45841c3715825535258216c715814889b580ddc1657f9a51757ec495157bb0b3057b1a9c8579ea3ef579c1b515783ff57577bd0bb576cb25c5754ebd3573b1c2b5730312c570ee6fb5707ae995704d9e256e344bf56d42e4b56cee32356cd521b56aa6c4156a432ef569290b2567c9b30567afa51567a1553566896be5654b91156418894562a613b56219b7655edf2ab55afda8f55a41e0155843f5d
  | 7, 17 => 0x5fe02dc65fbd4aa55fbc9cb25fadf6175f87e7855f84f7045f7b7afc5f6ff9045f6fd22b5f66ee4d5f388b565eeaff1f5ecf6f955ec992345ec347775eb277855ea9b2d95ea1a85f5e90d03f5e8cebad5e7ef6055e79bf595e71258d5e0e9ba85dece5a45dce580b5dc84d4b5db844de5da241285d7fe0e25d7e7ea65d64b2555d56f4865d4bcca35d40d7e45d38db445d29229a5caebc285c95478d5c8fb3bc5c8209255c7da8d05c65437c5c55a2c95c24eb255c067e855bafff2f5bab06e45ba454cd5b9583c35b79e0c05b6abffd5b67da115b1333835b0b5c275b0921b85b0339c65ad3fabf5abdcfb65aa1dc3a5a9fe9205a9af4d95a85d0505a7d67e4
  | 7, 18 => 0x65aea68f65968d996572ff8b65687cb865636d60655aac29651fe3ab650bf02b64e5eb1564d0687164cb943764bdd36464b5589c64b309b964aa460f64559dca643018b1641c20fb6411e48863f5b3fd63e0267063dd91fe63a920e4638b31a16377be18636a678f635480416352e4c26325c87a631af5886307cf5d62cfa91962b8d1c262a2d9fb629c80d262887c90627d996f6238d4fb62303cb26217e251621250be620606e561f6490261e083ba61c635b56174733b615e11766139509a60ed404460d219f960d1755060cf035f60a8604c60a62533609360d0607e638760560de76050a65c6046f3086041c1806031304f602380a0601bd3f25ff12574
  | 7, 19 => 0x6ad5cf626ad136d26acfc5c76acd70e56abe90186a7afab96a6405f66a53d8c06a493e756a487a056a363eb66a2eec416a01a0c369fcdaec69d07bb569bee43069a78be5698a061f6952f079694df97269349000691f4fc2691dedd969188e196901ef8968fbbdfd68dd81a868c65da068b8c03168aff11b6892436868574c7b6843d32168298c0967de180f67d4bcf867d23e8467a7d66467a4af046780b3c7677f7e4b677064b8670d5947670c1aaa66fa0d3d66eed1e566e5d6ad66e1b70466c4091366c3e77666aed5dc667d6d6d667ad33f66573a1566554fbb663a67876608ecf965f2654265eb944c65e9d27265cb24bf65bbbe5165ba121665b6a31c
  | 7, 20 => 0x6faf419a6fae8cc16f6916726f65cb5a6f612cdf6f3ec1ab6eed187c6ee6d7d06ed789996ecc02946ecbba596ebb97206ea6f1676e91edbf6e8bf0156e72e3af6e6ddc136e545d4d6e42f7886e4239d06e2c1d2e6e17dcc16e1788136da667d26d94bf156d8b90256d675c5e6d63e3df6d626c3b6d3a94766d23c3316d1dd8686d0235a36cf187d06cde65136cc6526d6cc2f9956cbf49fb6cbec5766cb5f6c46cb4b85d6c8e742a6c7ec19e6c5bbb586c390a986c1a21536bfd1bc56bee20406be1f86c6bd179f16bb6bd676bacc5066b8936416b86ac8e6b7906e26b7573746b467a036b3c806d6b38a9816b04926d6af912b26af0773c6aec74096ae56cd4
  | 7, 21 => 0x75f054d175e4624c75d6a006758bdb7a757a55fd75359225752ff7b0752b5977751dbfa675185e437516ccc874ef730874e1a08f74d68a0f74d1b7ce74c0cfb8746f9b44746a3c0374667a767450ef8874361583743361357400e17973fa654f73db64ff73d87a5b73bf068673a8e9e4736b7cf1735b7a317350a67e734d7356733c8c2b731e43a3730ff9db72f0b65f72eb8a8c72c98be872b0173d72a1e0f072a1824a71fab10f71d8d8dc71cb064e718ad0df717551a5716fd06a71567f3b711e407e70e9e37270c48c3d70a1c39470848c13703d2730702a97b6701c40427015d47b70130724700faf58700f2bca6fdcd8446fd1d1596fcc1c526fc1c625
  | 7, 22 => 0x7c2ab1ba7c2019357bfd5fe57be24af87bcf57037bc5391c7b3efcf07b366fce7b215b757b1919e97ae4d9f67ac0ca337abbcea67ab941ba7a7b86957a74a95e7a6d1b007a6702307a2e064d79facb3879f19d5279dc322079cbff76799e31e47954f5c67914c782790388cc78ff3cbd78cccec178cad40378bbc8bf789fd840789cbeaf7892f1bb785d8799785c97667856636b782d19fe7813a1457800ab4d77e612b277e119ab77d97fb177d68fcc77d155bf77d0fac577cd0a2277c6bb6977aea5cd77a24c897797d6777794a34f777c749677719d0877550f4f770deff176f04d2076ecd3e276e194e676dde86976cc204876b15967769ea58476870e25
  | 7, 23 => 0x824873418244d64f822d8d168204dc4b81abb74f816b45d28146221d812fa48b811f7aaf8106477380ecb8e380dd694780cbc43d8099d801805c76db804e280f804c5aa3802ad934800dab4a8004fed17fda33ee7fd266257fb3b13a7fa186cb7f864eb27f805a307f1a11497f18aeb27f1508797f06b3a97f03704e7ee8bd407ed8ec737ed093617ebe86437ebe417c7ea869a17ea826957ea48fe37e6f5d317e6ea0617e6985e27e5a01e77e3a42137e113c807dfced737dcbc00d7dbed04e7d9660cc7d8e389a7d77b4e27d5809407cf1c7c97cf0dc817ceaf6287cbc9fc67cae9bf07c807ce17c7ac5407c741c8f7c6acb837c60a1387c512cca7c4cbd13
  | 7, 24 => 0x8876ecbf8873edaf8873108e8860d01d8833630a882a5dfb88233c868806cd1f87fa127587f2ce1b87eaf9ac87cf518b87ccdf0187bdc56e87b1506c87a8a72d87a1c45487564cda874bb28b87315151871fbf3886d2a7ab86ce1ef98693e0338655fce5864ecbce861b1ae785f988d185d18c4285aaa251859ab174859aa3e28570e17f8544fe248542139f8540ae76852674108524db03851a5edd8518f4ed8514a9da850b341a8502ffe184e5af7c84b442118450fc58844a627b842af2b4841b2b0c840e590a83ef7ca683e064f883dbfba983c275b583bdf8d683b6790d839dee37835ec4ad834abb40831446b8826e92e7825fcfdc82542d6c824f2665
  | 7, 25 => 0x8dd1f33d8dc134838db87d098d99b04f8d7ff93d8d6947e88d624c058d48e1168d15a9278d105a4b8d027adf8cfa52098cfa3da98cbc930f8cb8dd7b8c9aebba8c9949928c818bf68c6137e28c2288898c0908428bfe69ad8bca830d8bc123ca8bbdf0a28baa6a8c8ba834568ba56b9d8b5c2ddb8af6f8db8ae570a08aa029168a78b15d8a786a838a6ec5d68a489eb78a341f008a0fd0098a0a24048a040eee89ecb5fe89e33fb089dfa68589d766d589d5295489d110a089cd5ed2897d8e7d8976929a8971bd86895db6348958c85f8946464e893ec09689384b048931ba8b891a429888fd51d188efd7f388dbf56488d8c4f288aec22288a8b4dc8897aaeb
  | 7, 26 => 0x92940cba928a28be926be1a392628bba9258e7a19234637991df81f391c6c4bb91bed7fc91bb351391a0bba291922973917bedc6917b2327917494fa914196309140e5fa912fb6e4911f36b19111ecf39105c45490e93cf290e0ac4f90ce9ec890c706d890bb5db790b296d390b03f3390888375907e9bb2906ed1dd906d4561905c79f49050e587904e42f8904b4e1690259efe901b3d3d900a9ec68ff4c1ad8fe6b5358fdb4c008fd5c3708fc7e6248faac4a78f9b29e68f4a56d08f4561108f3271f68f29eb878f0322378f00a6128eccc0c28ec044658ea520278ea37ee88e8be2818e7cad3c8e797de48e7933f28e0b415e8e0682918ddc21cb8dd8f0db
  | 7, 27 => 0x9718d8fa97152c7d96f4d86996deb0d796b625ee96ac4e6396a3f34e969b6ec6969b6a24968d47c2967c5cde965e1c719631c30296201ce4961f6e03960c66c79602c64495df7fcf95b4af3d95b19a119578981c9577c3e5956bdc0c95684cff955faa649558f1de9553e8e8952b79de950e306e95033c9594f1450994d4f65d94c218f294b6922494a7aaf5949dbe8a9488caee94860bab9472e8b29466da4b9458481c944c8f20944a645b94466bbc9440d6d89428c5b5940fbe6f940a19839400bcb693f64a9a93ea2b7493cacde793afc3809391d8c1939164d49391083c93689b969365b3d29358ee819350a040933e171593311a7b92eda5d092c8d797
  | 7, 28 => 0x9b5e11429b5a320e9b4a8fef9b3c79939b33f96e9b311c5d9b1a0a289aebf8219ad92d779ad7940a9ac5c8499aa0a3eb9a9a33259a8728319a620ab99a2c148e9a28e1669a1f96d19a0f11ff9a01371899fe111299fc6a9399fba19499ee7faf99e04ad199cc142e99726d0c99725430996e1d5e9953c687993acce09936a1ca98fb2ee398ea1f6598aae84f987916a298719341986264389859969c984ae55998402163983f192a983eb6c5982f73d2982426839823f082980dd3e0980b8f559807298397ff04e097e91e0697e5372d97dd6b9197c8e5b397c4d2c697bd0c16979fb6b2975c9609975b95ca97417b969736d55e973582eb9734b18b971b8db6
  | 7, 29 => 0x9fe3fd7b9fdf85be9fba8c1d9fb0e8959fac86f49faa6c529fa3e6ec9f7d35879f603c729f5ac9349f51dcee9f4c9b4d9f40d0259ef5ca579ef26ce39eea14b19ee6c2fb9edf6aa99ecd97fe9ecce1a99ec5d8cc9ec40b8d9ec2e0599ec23ae29ebe726e9ea5e4759e9a247a9e9364ea9e862e019e586e3e9e5260c29e202dba9e1cc3fc9e10ae989e02983c9e017e3b9df5c01b9dee32299de028d19dd13af89db6152f9daabfab9da308f09d96a9699d2c890f9d2829629d045f129d01b6ab9cf1c7bb9ce34dbf9ce12fcc9cbac1ab9cb7c0f59c8870de9c619ad19c3b86109c35e4c19c2bdace9c069b179bfcc0739bc5e5159b9b17af9b891da29b60e1e2
  | 7, 30 => 0xa49ab449a488406ca46aef94a4631037a45b4383a4552c46a454fea2a4446144a4295c5fa42915b8a3fdf8e1a3eb4eeda3e26fafa3c3e2a2a3b89d22a368bb6ba361a76ea3498ecaa33bf427a32e14faa32b927ea310fab2a2edb34da2d63672a2d5ce1ca2d2aa06a2c587a2a2b95169a2add12fa2ad2626a2aa1c24a294b0e2a28ce2fda27a472ea22d741aa1fd1d7fa1fcc985a1e5e695a1c86e9ea1c53884a198baeda17d0541a16f5cfba16dcf1da169b98ea1672a9aa1604323a13a1999a12fc91ba11bbac0a0e64c63a0e2e2a5a0c6c143a0b3da36a0b1a70fa0aefadea08f0352a086dbdba07095b1a06349bea03e25c5a0292fd1a02794a49ff587aa
  | 7, 31 => 0xa950e1f3a9473fb0a93b9b2ba93ada81a937a759a93035f2a91d0c8ca9133978a8e50ba1a8bdd4f7a8afbbbba8ae30d3a87cbcf1a87a6be5a8558b8fa8542dd5a840e5b1a8393c41a8385a62a82b593ba82a122fa8143bbea810d4baa7fca706a7bf2994a7af02cca7a242cba7991341a789ba0da7611a8ea73a7872a6fa9ff0a6f9f536a6f58703a6d23fe5a6c48760a6bae401a6ba0801a6b16d96a6812107a66ce533a661d261a652c231a64b5616a6413fa6a6150b95a6020892a5ed037fa5e8a3fba5bcf5a1a5a3ae34a5a19c53a58de344a572fcd8a57062d6a56afc19a55e633ba558147aa54bedeea5494fcda4dc1533a4d23a62a4b453cca4aaf058
  | 7, 32 => 0xae29d97bae2341a8adfac3d4adefc11dade20a81adc1f8afadbe9f2fadbabcccadb32888ad9d3500ad888eb6ad479e5fad463d69ad24d484ad239dcead1c6ab1ad178e4dad151e7eace813f6acc9e2deacc8b775acc50af8acbb06cbacaa4246ac92a1a2ac6c8812ac4bca63ac29b141abfb9f6aabf7402aabf6549babb80569ab783897ab63bad2ab62f1d3ab61788cab5d22ffab4d7c59ab118331aad9ad73aad49031aabc268caa76de3faa6d5190aa650533aa5f31eaaa516fa4aa4d9d05aa4d8bccaa471273aa37883daa352792aa342b65aa00c500a9eefd53a9df86a9a9c76f1da9c4aefca9bf9ceaa9bcc1d5a9ab3adaa9a62915a9a5e8dba98d55be
  | 7, 33 => 0xb1c5136bb1b67992b1aa589ab1a57604b193e482b1744821b16c9767b14c383fb136cac5b12f2593b11e74eeb119810ab0eb9e78b0e8fb43b0dcd3b6b0d173aab0cbfc68b0cadd84b0c2b6c9b0b5dfc6b0b3eb8cb0ac9ee0b093702bb08c0194b084fc6cb07fdb42b0704e66b064fe71b06353a9b055b479b0528151b02fcb83b0129014b008f669afe208bbafd8bfe1afbd1f5fafa641c8af96640baf875c28af86252aaf6e01daaf6ce166af601778af5b8cc4af4d30a3af477910af3abee1af3a664baf044f63aefb0d4aaef93d60aeeaab5baee6ef2aaee0bd9eaec1be13aeb6b802ae95694eae8f79a1ae81e2a1ae7609c2ae6bd0eaae5b2fc7ae3dc6a5
  | 7, 34 => 0xb7bdd87db79b9d43b79567abb76d9f7cb70202f1b6f97bc0b6f50fffb6e517a9b6cde97eb6c342dfb6c240dcb69893adb6956085b686afd0b6395de6b5f5dd86b5ec2bbdb5b2ee96b5af07f9b594a0e0b549bfeeb540f241b50d3979b50a2e59b5071f06b4d07d78b4c77e7bb4c13048b4b43b01b4a5a8d2b49a0e12b496a670b48f4924b4802739b46b94adb469e701b45c1ae0b455c2f0b40faea3b405500eb3ef0400b3e7c946b3b99bb5b3680c33b34114bdb32fbeddb328fcf1b2efa9cab2d2a895b2af78edb2ae3ab4b2acc4fcb294067cb27dcc93b2679f70b262fc74b25a31d1b24a32e4b2384f59b22ba406b2211ee0b2142571b1eb7658b1e9ac7b
  | 7, 35 => 0xbd965050bd874c2abd758a18bd73cf41bd69c4eebd690a13bd4a2bddbd44bb7ebd3a0ef0bd25d7babd0d4537bcddd2ebbc9af715bc945b81bc819cbdbc76c8cdbc4a2129bc37cfd0bc190613bc16841bbc11c9e0bc08f2dabbccb71fbbbb1825bbaebf8cbb9bbf5abb062024bafbcc69bad6282abac8bc7cbaba09b4bab2a96cbaae8fefbaa2eb6abaa192d8ba702795ba49024aba3e9a30ba381ee7ba2ea226ba07c7f9b9bfcdc2b9bb7e14b9ad9150b99dd1beb935a61fb93272f7b931e5ebb8d56787b8ac05b8b8ab55b8b8a4aceeb8a334e5b8a01856b88c177bb86ef757b85b3496b8251659b80029c7b7f40649b7e895cdb7e5d99eb7e530efb7dc22ff
  | 7, 36 => 0xc1fc019ac1f39419c1ee5220c1ec0e17c1e82bb4c1e45a51c1de725fc1cd33bac1a0fda2c199ea7dc1749118c15574f2c1555f47c14e4aeec14dc8b1c133ad19c130435bc10d9207c1065b16c10148dfc0fc5b94c0d63e63c0d4ce56c0b24df2c06aba87c040ceeac03d6de7c0290e52c021e8aac0172ed1bfc5d11bbfaabf5cbf8e383bbf8b2360bf835297bf57004ebf4af099bf4a0935bf468297bf220d0bbf1af8b4bf0b1571beefed30beefc134beed91eebee1f9a5bec69cddbec317f3bec0a53dbebd7215beb78598beafd096bea852bbbea57ee9be9730a9be5e0f4ebe57b7b0be30fe2abe2d8987bddf313abdd9f0aabdd6ad2ebdc6c51ebda16db7
  | 7, 37 => 0xc5f3a45cc5d7c782c5c26e8fc5b45216c5a7a6eac591e736c58dbcbec583c709c58093e1c55bcc56c5458324c53adcf8c529fe4fc5255babc5166a2bc4fefd85c4f84c6cc4f025b1c4ea44c6c4e814ffc4bab5c0c4a864fcc4a385e4c49c64cfc49030a6c459b73fc43dd40cc433c748c4165e82c4131c97c40fee48c4045b33c3eda520c3e7fe70c3d73c5ec3d3b0b0c3d30c3cc3c5266ec3b673a9c3a61561c3a42ca9c39f9f98c389f4c1c37b75b0c373383bc3720fcac3608e1ac3460ae0c328f589c327ca55c306b21fc2f77cdac2eb17fdc2d4d0bac2d2bc47c2c0bbdbc2a5f199c26ac619c26549ecc25456e4c2504b82c23f8633c2322dc3c1fc530b
  | 7, 38 => 0xcb2f6c21cb2bf6b4cb1fcdfdcaed1d21cac0ab5bcaae2253ca9aec82ca8f1837ca7e5687ca39edb4ca380914ca21df9dca1d13afca0ebf73c9fe4788c9fd9282c9dd14b3c9d5e54ec9ba526ec9aae1b2c9a19455c994a066c992f493c98d9afac98a3c20c9677a06c9293924c927774ac8ed8957c8ec10f6c8eab6f0c8e5261fc8ae8308c88ccfa3c830c9f0c80ba1cdc809390fc7f80681c7e7166ec7c213fbc7c13711c76fec33c76e83a5c76c2398c76224cec724a330c704a2ffc6f9e5f1c6f22815c6d63d5dc6c841a2c6b92d9ec6b0c3dec6af3317c6988128c69135cec689236dc6835d3ec665be41c64c4fa9c6419459c63604b1c6315a44c6025fcc
  | 7, 39 => 0xcfbc6676cf98e5cfcf94d9c6cf87321acf78c5ebcf6e674acf6a0422cf3dfd6dcf328514cf1b951dcf11b43bcf1057e6cf0f1ec9ceee8233cee25172cedd2a13cedcda57ced1152dcec34795ce8e1549ce773a31ce767132ce5bec60ce45232ace3536e1ce1862abcdfc34f0cdb00842cda395dccda2c50fcda1aacecda08527cd9f200fcd704319cd6ec35dcd25d0b3cd217d36ccfbc525ccf24adfcce530bdccb9e8c8ccb6c3eecca65d58cc91dbb5cc8562d5cc631b9ccc4b9592cc453f00cc43b551cc2d98afcc1866accc13f205cc0997becc014114cbed95f3cbd25794cbb05289cba6c5cacb6f1838cb6bd77ecb5ee674cb5ba59ecb56eebbcb51c617
  | 7, 40 => 0xd4b8f563d4b76b4dd4a54406d487b4bfd46d5090d449238fd446f2b7d44294f7d435f714d41957c3d40ed61cd4041240d3d30a50d3cd6f2fd3a5e260d39f5047d3683c8ed34d5430d33d0a80d3027b42d2f559ecd2dd3f7ed2b4a1d0d297939ad292defad2928700d27f7b2ed25af86fd256895ed227d0dfd1fc2969d1f3036fd1eaafe1d1e93b11d1a2f900d19733d6d187f2c0d17c8649d17c6e06d14d1e6fd10b41d3d107817bd103407cd0f9f2e2d0e580fdd0e222d5d0dbf7bcd0c25c28d0c1ca69d0b0b45fd092f511d0915824d0717d31d0670f97d065e463d0653eb8d029320bcffc6a4ecff84ee9cff3c6b2cff25d35cfe750e5cfde2d16cfd8c922
  | 7, 41 => 0xdafbf0a5daf3300fdadc1a12da834fdfda5115b9da4b94c9da3b1913da39142dda3860f0da2c88d7da2194a1da0210d3d9eb3274d9e10c6dd9d515d2d9cd5b5cd9c6c325d9b25c70d972f20cd96e90b3d95c60dfd95092a7d9295b97d92316b6d911d691d90a05a5d8ddec04d8d5da3cd8d373d7d8cfb183d8a63b6bd8654056d861a1c0d85471a0d8480577d8322011d81e85b1d7eb936bd7e2e016d7d07c6ad7c51c0bd7c48194d7a50fa5d78ffe98d750dc1dd726f36dd6da5928d6b3fea9d6b3e7b9d68d4c1bd6779cccd66a029ed64bb7e8d6433e3cd62e5b37d6254de7d6165768d5c67f50d55db243d554cdaad54f5916d54644a6d5317b53d4ba9e75
  | 7, 42 => 0xe0766f08e0704510e05e00cee04956ece046cba2e02e3502e0135864dfe7e78fdfc86f5ddf9a0141df891486df845da3df83d173df685692df5cdb09df5cc750df483b86df270548df175881df07d566defd97b0def44bc5decf1f06debc871fdea1f402de8a1147de650b96de50589fde47ac5bde3cae1eddf9737eddca36ceddc20f4eddbae480ddb8ba2dddb66ac9ddb323b5dd9402f8dd816db9dd3e030bdd243018dd197fdedd09a44edcbffab2dca20690dc6f13e4dc5a2452dc527a51dc3571cfdc2cd081dc16c2a3dc0878dbdbfc2e24dbd24187dbc8b804dbbc35d5db9d5b1bdb8b2e63db743296db66f22adb578565db30725cdb171774db08925a
  | 7, 43 => 0xe5453c13e53d8667e51135f4e50d329fe4dac9f8e4a6f8a6e4a5b8e6e49f309fe4942e7be490fb53e460ad01e44c200fe43ed26fe43b9f47e4211166e4019f2de3ff11cfe3cf4fb9e3c4cc07e3c48f05e3c2ec10e3c138d5e3b4a102e370170ee350d2eee346041ce33c8db1e32e736ce3258f39e3225c11e31a7371e3176ffee2ec6fd2e2e6a088e2d77eb4e2d09974e2b55fe4e2a2295ae2a1b79ae2806e96e2413ca7e2396ecde2358c6ae2317988e22baf1ae221c922e21b9e65e215b673e1ebb5c1e1e5382ce1e17512e1dd772ae1cdf40fe1b2bd11e1850cc5e174ec52e1502ff0e133e1d8e12d4f15e0f364f0e0e99206e0b39e94e0ae1454e079047a
  | 7, 44 => 0xeab2daafeaab4279ea849342ea7a909dea7926d0ea611071ea599063ea2a0f20ea1857b8ea0db107e9f961ade9e558eee9e225c6e9e1f430e9dd9122e9d1cafce9c2ec45e9a91102e98834f9e95d7b1de94ac208e94a3055e946a70fe924cd6be9083322e8f74ed7e8e8b7a8e8d880d6e8d2b2eee8d1fb19e8c9b68be8c2a9a5e8590283e85699c5e8565bd5e83c8e3be83c4504e82f4a95e81b37f8e80916a5e7d35148e7bd644fe7b15402e7a1f404e795cea4e780b47be76204e2e74746a7e7296a62e719a081e714a3fce6fefd5be6c06781e6b8b1f8e6b31ef7e6252838e616ee12e5e723c9e5c6bb46e576265be571c1b2e563cae1e55c9fbfe545ad22
  | 7, 45 => 0xef84f44def69c928ef602d61ef5f14f1ef5ecc82ef44cd6aef2fe681ef0c0e1deee9f28deeca0b42eeb7bc7cee96c37bee93f1d0ee933074ee8c8905ee8b8057ee829797ee5619e6ee392d76ee231578ee1d5a03ee1067baee1032aeee0fcbaeeddb8b55edd66423eda197e5ed89cfc7ed63ca45ed5c3a11ed37748ded1faf0cecfaf159ece0d494ecdda16cecc91fc9ecb69e90ecb3fd4eec9adbffec966d37ec936a19ec81e83bec7af965ec755780ec72472eec4ba422ec3af6a9ec104efeebddad18ebdd9d4cebd27e8debbd6d80ebb69fa1eb571211eb567721eb4dbe4deb246135eb245977eb1d3ff0eaf8b5a5eae156a1ead6a062ead1ea91eac3b11e
  | 7, 46 => 0xf4cfce4bf4cca799f4b48496f48fed65f479d90bf46997c9f45ba597f458b0aef43e0a9cf42884eef40e0cd4f404e471f3ddb378f3b80d82f3a5b6bff38802d6f3469893f32c9e00f32bc0e6f32aa034f32255ccf30ebf04f30df1b5f308299af2fc8deef2f6deb4f2da6e2cf2cf95b6f2b7802ff2821d07f267c4f5f261849ff2517cccf235c6dff230ca04f21ef25ff1e4948cf1ca4bd1f19abd9af1763d7bf158a289f1519f00f14410e8f13d0ffbf1241ef9f10f2b1ff0fda704f0d8da42f0c89c38f0b29f6ef0a1262df09c82ccf09ba877f083c278f065a23df063a947f060761ff05d85e1f05b68bdf0466515f044318bf02b0ac6efc8bc13ef9edcba
  | 7, 47 => 0xf9f3cac6f9eb7dc2f9eaf6f1f9caec9af9c8de69f9c60c02f9c052c2f9b943a8f9b57a17f9851a6ff9711750f95f3747f9491aa5f904ca64f8e804baf8c03208f8b2fae9f8a565a5f88ebb96f87bf43bf824510cf81222f0f7fc601ff7f92512f7f436fcf7f37ab1f7d6bc27f7d12031f7cb7ce0f7c66fc6f7c594eef79a3c59f7969650f795ecf4f76a842ef74e7408f74e553bf734eb40f71b8a93f710012bf6f3e305f6d68f3cf6b57717f6b0fc09f6997081f682fbfcf67bbbedf678a2a8f6642105f60f5197f5f98e3cf5c82750f5c64e18f59ae6c0f57d39edf53c64cef5219738f520d3d8f519e140f4f64220f4f60467f4e6499cf4dfa87bf4d6e3c3
  | 7, 48 => 0xfee560abfedc6b3efed93816fed4abe6fea04ec7fe9f6d7efe968fd8fe9172d3fe8834c7fe86ff4bfe8667a8fe71171cfe33227cfe2f3c96fe14da47fe0d7fadfe0c6b37fdfdb85afddf2910fdd4482dfdc3575cfdaba7f0fd842556fd76c08dfd6d3ae3fd66e094fd3049c1fd11cdc9fcfeb7c4fce3d16cfcdc9626fca84280fc86716bfc7045fcfc483fa1fc1c0cd7fc19eb1bfc05a016fbeabbd1fba5da89fba0a5eafb91756afb8364dcfb54e5c9fb45d941fb42a5b3fb4212e4fb3ca9b8fb3799b1fb135e26fb0c7e3afac47a00fab0a1e4fa993aa2fa90ed54fa8ceb9ffa8aa873fa704015fa40d9cefa227688fa1492b1f9fe0739f9fd224cf9f4e509
  | 7, 49 => 0xffd6753cffd1be59ffc7fbdbffaa3bbfffa4cd63ff96aaa1ff920441ff91aac7ff4aaed8ff41040eff3d6dcbff09e7d5fee8fafd
  | 8, 0 => 0x176dc61a1735a80f16e3d3db168aa1d416146e5d15810b95151c1d8c14e01fcb14b69fc9147d4bac146ba58e1455233413a53d6b1365597212b5b6bc11e4b93411e47d9c10f09dc510cf8758107fec2310333ffc10124d651006bdbd0fae88920f2c21390eb8ce0b0eaa8def0d95df7a0d4c2ebc0d2b6d5f0d0bcd0f0cd76b2b0cc835e60c144c070b7e5ce50b1fa5300b0466250b00fc670acd14a00ab8c1990a9ff33e099997f408ebb1c0082ec85a0820b1fe07fe429307baa29c07464324065255c9061ada35050e399904eb14c4045c266a0419bb5603a72020039086ce038c372002db0ed302cf878b025cd0870254648e0232b861022beda20093fbeb
  | 8, 1 => 0x2ce688d82cb759942c7270a62c3f529e2c3b72f42c0a27d92c0645762bfa44df2b82c1162b0e83a82a4728142a2e7ee62a2246d82986f63b297d23b629767f7728f9a021288b4b632817c8872792c85a278723d5269fb67f2649f7a925d931e725d2ef002559cd312515433d24cca9b123bbeb80222df85922252aac2215779e214e8c0c20635ecf2013f7481f88973d1f45f88c1f2e6b4f1f019f701ebeac0d1e89ae6f1e6170631e52c7bc1e151ad01d9823f71d0dc38c1c8d9c291c684ca61c2bb17b1b7d41671b73b20c1b4d3f551ad3f9881a816d6b19bbc92a196592d218dfd7d518c7225318ad9363189f9fb91847f33d18472a3e18415b6a17ff4bcf
  | 8, 2 => 0x432ff05342c1b1d9428efe9d41b5516f411bed5740a4db71404c74f93f7bcc053f38e3843ee7f0a23dd5d5d53d541e1e3cfb59403c88bab03c7912313c71d06c3c2235d83bc112c23bb54d983ba9610e3b295b953b1014283b0050263adfe42b3a83587a3a7958593a547b843a2aa19239b97409392fcdfd38948af4388d7388386ffe98385350a337f559d337c9c3fb3727e7be367e2d8c366fe84f364bb271360bafb535d51725359595c53392d31f334360813247f56c3229bb8f322752d1318c9d673117ffb330e024163083d80330833624305fae1b302e58b22ff5e1442f3483ed2f16662e2f0e3f732eb006fc2e6398882df1ca722d3138ba2d0d46bd
  | 8, 3 => 0x5657a5ce562e68c0561ca42055f0984f55db8742559bd678556af7f054ff706354e57e97549d42cf54974092548576945459f7e252f0ccb0525a5ec651f16b0a51b779945182bcc051692fb45137ba435136fe9350d16f5950cabd514ff0798d4e9130f54e5924bd4ded082e4dd2bac44dceb5854d9e35834d73fffa4d5d3ce54d5aa7734d16b6164bfb90ec4bec0dd14bdbdedc4b6e49b24a971e3c49ea2e4849a72e4849a27765497af4cb48daa0e148a7cd494820d57c48097d0047f781f847e02910478c1c82473799a046b295b046572a7745bb74dd456958aa448962ae4425aaaf4425a29c43fa394d43f32f9443d1633f43a45cc643910bce438f8170
  | 8, 4 => 0x6937f48968fd90c168a5190d6859732868581990681bd21c681a276d6811789567fe6b8d67a8b2e96794da4f677bd41a6707e96a66a48b2d663a3ff765cc3d256561cb0a65602ca664b7f4626432ac73636734676346a56262972abd6264520261b53a8e61b406b6615360ba60fd3b1f60d3977e5fdc9bbc5f9bb89a5f8e45915f6f3a435f3eed9a5ee842765eb04ac75e5a5d9e5df04c6d5dd0ddaa5dd0b3515d49daa85d1aa7b05d18de3b5ce9d39f5cd599f15cb83a9f5b6fb8c25b600a505b4f34d05aba9c8e5ab09c6d5a624b4d59ec566d59a30e0f596e2518595888665935cc6458297c2e57a7e989579ddafa575d5f3b57558e4f573dc8ce56b486f9
  | 8, 5 => 0x7ce1451c7cd795147c7eab267c6f50277c4941047c2945ad7bc249377bb8c38d7bae35bc7b5d56737a97eedd7a5ce0897983225b796e0521791712e278fcbddf78fc2a8e77fa2e8177aabff17794a34f778435dd775d16b1766bfb757644adbc75baee18755b89d57500ffc174fed94174ce84a673bd8ac473b39f12738270077296cfd07259957e7203962c71d28de97192213d7177499070c7e10670ab0366706a7b097005dabe6f2462ec6f1a31866ef8b9a66eb4dbaa6eb272ec6eb12ae76e2022446daa9d9b6d9e86056d1c516d6cb26bb96c84b6206c4220756bf77f8e6bf5ffd26bbda42a6bb0e3bb6b6c6d326b6b37b66b41219c6b3e00636968c89a
  | 8, 6 => 0x91f21f2191c4aa46913ebca49067685090604b638ffdc2928ff4c1ad8f9601818f4d25cb8f0269148eac08638e0dc23d8dc528b18dc2da5e8d5d918f8d4481ca8cb46a808ca592208c737fd38be0b38a8bb8986c8b6c703c8afc93f58a7e63218a4c0e6f89c516a289790a528900634588485bfb87fc56a687fa127587f969cd87db361187cc1e6386676df985d609e5859770ba8560cba68527401084d8724e846e6adc846ad76e8304681d82b4482a828abfd2825e11d2821253a581d80f6381a6126381442d79813c9c598114682b80ca20f280a85931809f3ad67fe919507fe3fef07fbb106e7f7a16fb7f1f868a7f0040ef7e798a957ded13067ceaf628
  | 8, 7 => 0xa27d0eeaa2272630a18262d4a140e4c9a0c242fba05d83d2a04d543c9ff254829fd4a8919f74d70d9f0bfbd39ed85f909eb21f6b9eb181b49e4877dd9e40400b9e3f26d19e0b503c9d278b3c9d2056ae9d0e3bc09cfd7a789ce6e84e9c96a1ba9c94bc229c2bdace9c0fa9ed9bf98d4b9bf277de9baf65979b474f359af766289a279d929a18b1df9a14dea999d4fac399336ea299028b6a98c4a86e986a027797e2040597cade5a976f412f974577479744a7ec9715f80b96be7f7a9675e229965df89c962178ce94f2c3df94d4f65d949e503e9429d14e93c8e8e993c17cdb93894ce8933fa714933170ce92f7f38492e6c5f892db3fb992c354ad9290d992
  | 8, 8 => 0xb700d2a3b6f5c38eb686afd0b67b7658b65f2d36b645eb3cb5bed94cb5a232fdb59f567bb549bfeeb5462c80b4da7167b4bd2d15b38f9d3cb351a39eb31c75bfb2f008ceb2e6fa18b2d2a895b2cc7709b1a57604b1a04c49b119547cb0f4c0c9b0a11c10b048aadfaf7dae82af6606f1af3935c4ae12d086adec450ead91e280ad79c6ebad654d41ad362381ad1e29afad1063e5acebae94ac90fad9ac898aceab757b7baac75e20aabdf950a9fc5ab6a991ac02a98d55bea937a759a840b80da7f78d4da727ad92a7167c76a70cbe18a6d1fcf0a6ce54d5a6660099a525d304a52541ada51f168ea4a6f237a4729546a41ffa6aa33fa120a3352547a31a4d9a
  | 8, 9 => 0xcc20cb57cc138f5bcb8c978ecaf033bbcad21e93ca9c7d49ca61fb61ca1d13afc9e8970cc8eab6f0c88f3f4fc8478375c818e633c7916cc1c75ef1a6c752dc9ec67d9e7dc5dade93c5ce18f1c50964ebc4f21481c48b1e0fc4573e7ec346d39ec2a1d1f0c29b8d0fc26dc188c1d2ca17c1730595c14bd24ac14197e7c1417107c125c85bc08e773bc086b080c0514c3bbf6b07b4bee9174fbee785d4beb30845be8f1cf9bdee6d33bd8fbf92bd677566bd50a77dbd215f8abd1e2c62bce0b2e7bc80e4ffbc46ee01bc3980b0bbd44f38bba991e8bb868077bb35860dba2f7d93ba03cf20b96c4a99b939cf7eb931e5ebb91cf89eb812f2dcb7890a8bb74461d5
  | 8, 10 => 0xe4a5b683e2bad871e2ae9235e2a929a4e27ba15be1f4a98ee1b5f039e1864986e183165ee0027c0edfa49711df2b68abdf1f6cb6dedee97ade6f094addf97ec1dde57a71ddc703a6dda1126ddd9eb97add0ed021dcfed4a5dc9d17cadc77dcd8dc70d9aadbb03affdae2c09ddae2a5ffdaa39f4bda85ff2ada2ac12eda0e4098d9f1bf8ed890fd71d84a36f0d8105caed80db934d7a9a9e7d755e435d6fe3960d6e11357d4a2c0a5d3a81fe1d3a0fd88d2fb19d7d2ce0addd2b0e20ed247a5cbd22cdd31d2041c16d19d980dd18e7e7ad1509890d0cd98aed0998ab2d04c9cf6cfe46598cee9adf9cedbed26cec95c87cdfbabc0cd9c9155cd398535cce0f101
  | 8, 11 => 0xfe7661defe32ea61fcaf20ecfbf60d31fbe4de7dfbccf520fb6d237dfb45fd53fb3d5073fb2ed2c7fac139c4fa9cb574fa94420cf9b50ac6f96bd302f8e4240cf7338794f718576bf6e84759f6ac8fc7f61c836ff60a5262f48cdf98f42feaf6f42228b0f3f1549ff376e221f33846a4f2b5c4adf2b164faf27ee9dff224e6e1f209136ef169cc4df0fafdacf09c931ef08226a2ef579724ee11b441edfa156bedbc07f9ed7b2118ed32607aecf4294becbe6c59ec619020ebc455dfebc3dba2eb8cf794eb4dbe4deb0ad2a5eaeeebd2e9f84db0e99680b0e9784f08e930f57ee8f8fe7ee8c68363e88a3dc0e7d23e51e6f418d4e6557e46e649d77ce58e05ef
  | 8, 12 => 0xffc2b8deff51aabafe99ab4bfe84f40d
  | 9, 0 => 0xf7629b8ceef68c10eb4dbe4de6675ac6e5e062f9e1b2bd11db956352d5895178c9b9d25cc17b78fdb77b56a7b0754439972b607f91b0e21c894c85118649cb3d8591cbce826544007a30672770706f8b6106611b5e4e04b85aa0406456dc861b0617a70d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xec18a0b188800594001640500bb28002c80a010000000000003ec2120b210805d84041640100bb24002c40a00078592500240286b106a8048045925494009009b2c212a01200164d5250024028e02a600148040000000000013b22002c20a004658835402402ec9800b182805193549400900bb24202c42a00760410584040064b084a804800594301643500bb26002c60a000000000000001000b24a0046045d2600203900bb24002c40a01720d530002402ec9900b192805d82041620100bb26402c64a00760c1058c0400
  | 1 => 0x1802060026041018c00004ca80869810018840500302000040301c6000046454008c00004c0aa07180000800500e302003086081460000000d500880800ca18205180000812000e30200308649006000046402018c00006c82c40981000150500a302003108081c60400304c0200c0000c2182071800000015002200001000301c6000006944324c0000c01aa40180764c4058c54006ab10808048045d2600204900800c2a9001181764c045002402e42020a01c805d94301643500bb28402c84a01164c025002402
  | 2 => 0x2026001460400434c0008c08000a82809181000003000220200034a021a6040030544324c00006098009181000c8500c9300001824a8046000000814028c00006012801181000020381230200182409806040063509038c0800c21aa409800018853501302001b2801806040020480048c080000000600820019531040300001aa6a00460000354c0200c00002c82c8698100000000c81040012a4a00c60000610c9008c00000c01407180001013508130200182a021a604000000000000800000000508200145520c1300
  | 3 => 0x318808146040006948404c0800c019240180000990500e302001300a80c6000040500038c08002099242180000c005880300002020a01c6040005480038c00000000000000000413244030000328848046040036514008c08004c82c60980000190590d30200300868246040065500300c08008002c80981001085010930200282a021a6040001814028c00008080405181000d9059013020021260a1060400460c1300c08004290807180000190280e30200312608146000006494048c08000100c05180000d925402300
  | 4 => 0x2028a1826040046416304c000064a0264181000d80541230200000010244040060508028c08008c804071800018d424c83020001407024604006250d430c08006a9a801181000810280e302001b0409006040016416404c0800ca18203180000800080e3000013260100600004050d400c0800c498a051800011520002300003288081460400264c4210c00008c80405180001804340a302000344001c6000036480018c00006022801181000d90080a302003008680460400610d5200c00006c02a03180001942040a300
  | 5 => 0x2324a00460400404c0008c0800a4a8860980000990590d30200192030146000050540324c08006002c609800008000806300002304090060400000002044100020880071800018c45481302001326010060400604c5310c00006098005181000194500a302000000000420800464c0048c0800ca21a05181001804340e3020022a801806040006880038c08006aa1a01181000d9058c13020021a050246040000000038410004c82805181000150281230200182a01926000061095008c0000c09926418000148510c1300
  | 6 => 0x182600146000036480008c00006082c601800019530080302001b04090060000610c9038c0000c620201181001804240e302002324090060400264d4008c00006428086981000153000a302000320b1926000026402038c00000a9800918100109400c03020031086980604000180a038c000000000060818001505006300001aa4000460400600c9038c08000d2908698100080028123020018a60988600006050c028c08000a828071800018025402300001024001c60000624c5210c0000c299264180000981040e300
  | 7 => 0x308609806000026002048c0800caa1840181000190180a30000302841006040032454028c00008698009181000952500230000218a021a60400354c0008c0800649080318000181254c0302001926400c6000060508008c08008c82c20980000810080e302003008a9906040016414028c000086a006018100195200023000032a801006040025515008c00006c1020518100181420c0302001006a0046000005402028c08006098003180001485010d302001900b19260000620d5008c08000d288609800018843402302
  | 8 => 0x182a42026040060095048c08004c82c80981001153240230000300629006000016416324c0000c019205180001803240e300001aa621086000036494008c08006010009181000c02000e300001b2208146000032402028c00000d280649800008130080302001008a0146040065081038c08004c82c409800001a500c9302001808a1006040035501008c08008081409181001803548530000232649906040043402048c0800642806498100019250023020002a010246040063501038c08004c80403180000952500e300
  | 9 => 0x1b28a0146040021140324c0000a6a9080981001013001230200182010146040046495300c08006490801180000c932002300002326a0046000040500300c080080a80849810010942002302003008a9926040030080018c0000c418260180000d820402302001020b10060400620c1300c080084a1060181000c925406300003006480c600006050d430c0800c422a609810019432402300000000000000a0000016404808008c92801180000d9214843000032a601006000026416104c0000c4a0205181000020280e300
  | 10 => 0x21a860146040060508048c08008c82c64980000c1250413000010207024604000540e048c08008c90260181000d9204803020022a841906040062115300c08000a80403180000190281230200210601006040045508200c0800c4182031800018843412302001b24001c6000036402048c0800a2a88609800018c40412302001aa4a0826000005480018c00008402c84981000c9304c83000031880a0060400650c9008c08008080409181000d94000a30200312609806000046540434c08000c9a805181000d90500e302
  | 11 => 0x18a601006000046015028c08006002c609810001a20006300001b24a01c6000036500008c080060828051800018143012302000000b1824000065402028c00006080403180000c90280e30000034a6202604006010d300c080040a1a64181001943240630000102869006040046416204c00006090003180000c1300023020022a801006040036454008c00004002c6018100184524c1300002326a80460400624c1300c08004c02a0718000144500c930000000010144040025480048c0800c0a12011810010905908302
  | 12 => 0x130208806000030501300c08000c80c07180000800280e302001024000c6000062101008c080060a2a01180000815210d302001026a8046040020501200c0800c620240981000c120002300000326a0246040062101300c0800c6a0280181000411000a300001322a0046000025480008c000086a18011810010d0280e30200182050246040032484038c000000128011010000a0500e302000000101c40400214c1210c00006c10209181001893040a30200310608046000040416300c0800809828018100080058c0300
  | 13 => 0x202800146040020540434c08004a98201180001010280e3020021a0101c6040060145324c00006080c07180000c100812302001926210860000264d4018c00004c00407181000c5310023000012a4a0246040000814038c0800c099201181000c53108030000182801806040032495008c00006c902601810010d2500e3020022a8a0046040036540324c0000600040518100119204123020021a640146040016416304c000060a8064981001843240a30000300a4a186040042080048c0800ca2020718100185304c0300
  | 14 => 0x200600146040060515300c08000ca2807181001010080e302001820101c6000062101048c080062992621800008005881302001824001c600005254c404c080060a8062980001804348030200302640146040036481200c00006282c6218000040150023000021a640046040036141420c0800a0a8062980000d5310403000021240a1060400434d5028c0800c4182071800018c52501302001880b18a6000042541420c08008c98005181000985010d302001926400460400610c9210c00006428864980000d940012302
  | 15 => 0xb1824040043148434c080064990091810019543002302002326a0246040006948304c0000c099001181001803550830200000a400440400204c1200c08008681c09181000d535012302000324a01c6040045514028c08000002c86901000d92040630000030070246040065041028c00006c90209181001814200e3020032a8419060400654c0008c08000101409181001894340a302001000b10260000604c4100c00008c98001181000c002812302003108681c6040006514008c08006402c649810000005881202
  | 16 => 0x102a4202604003040a038c0800c099201180000d915480300001b2208806000060548404c08008c9920118100119304c0302002128401c60400624c1200c00000c82c849810014d5310930200180010246040063509300c08008699009181000c105880300000000b192400006510d008c080086a1840981001815210d30200298a42026040036540434c0800c218201180000952500230200130208046000010416100c0000c0212601810008003812302000346a1026040060509420c0800c2182401800018532406300
  | 17 => 0x1924099060400604c8048c08000d282861810018c40480302001924000c6000060149434c080086a1064181000153500a30200232608146040046481038c0800c228264980000c005880302001020a01c60400434d5008c08008410007181000c9510c130000102010146040035494008c080040982401800008521002300001b2428046000046414048c08004098005181001010590030200292a418a60000104c1100c0000c498a40180001804240a30200202070246040015454038c00000d18005181001803240a302
  | 18 => 0x1924000460000354c8400c08006a9a80318000019058c93020021286a10604006050d008c0800ca98842180000d92040e30000292a42026040040548434c08008a9a84098100101354023020031a8098060400464c9048c08008602c86981000c130080302001080b10a60000204c0008c0800c428a60980000c005900302002006002460400064d4008c08006ca0007181001950080e302003106a8826000032414028c00006080c05180000c10080e302003108699060400614c1018c00004a99203180000c900806300
  | 19 => 0x346002460400600c9048c080084a028418100081500c9302003286081c6040036015028c08006081c0918100100058c03020018a6201460000254c9008c00006480c07180000d92040e302000040501c6040060115300c08000d10009181001015010d30200182649806000015454008c00000c9a80118000195420803020022a608046000035481008c08004081409181000d53500a302003026a9006000030402028c00006c90a07180000d8254123020030262804600006050c008c08008090280181000d910480300
  | 20 => 0x31a84a1060400404d5400c08006c82807180000d5454023020021a861006040043548404c080060814071800009940080302001b22081c6000050540324c00006480407180001803540230200292a021a6040032480038c00000010001101000d5350813020031280a0060400324c0200c00008c9820918100145510c9300000800b08260000354c0200c08004080409181000193500630000102600246040060109048c080040a0060181000815010930200282a21926000052548304c00006ca1064181001495210d302
  | 21 => 0x6082440400000950088000000288609000000025500202000000301c400000008100880000001800910100000058c5200000004090040400000813208080000014071010000045402200000006a80440000000d510480000a0a90869810014d531013020021a80a186040030080028c0800a0a808498100189314c4300001020b1806040043414038c0800c099264181000d54340a30200082400806000043402028c08008698005181000c15210d302001826a8046040051540324c00000d28084981001885050d302
  | 22 => 0xa019240000000411008000000128011000000031402200000004a08240000000810188000000290809010000040402202000006280c4000000080008800000010205100000000280e2000000003014400000008403880000001aa4010000000304c0202000004000c40000000552008000000182401000000042508202000006080440000000c5200800000021a6090100000510c9200000000a01c400000000202880000001aa8410100000054062000000080980404000010d038808000010a0710000000324c8202
  | 23 => 0x601004000000114304808000002a0710000000430122020000060a0040400000d5204808000028286901000003140e2000000084a0240400000d5400808000018801100000001040e200000006480c4000000081200800000001c09101000003140a200000008402440400000c420080000000280510000000400c02020000020004400000014c404808000018260100000003200e2000000040814404000008003880800001820510000000404c12020000060014404000014830480000000040310000000058c4200
  | 24 => 0x6402440400000d4204808000002c401000000035485200000004a81c40000000400288000000014091010000035081200000000a01440400000c12108000000082011000000035006200000006481c40400000d521080000001aa409000000032402200000000a8144040000002038800000020209101000004500e2020000086814404000010120480800000a8071000000035440200000002a8044000000041200800000019240100000004050020200000869904040000080038800000021a86101000003000e200
  | 25 => 0x840144040000014038808000028062900000000588020200000a418240400000950088080000128031000000010406200000008a98040400000c103880800000800710000000058c020200000408244040000081008808000021a40101000003200a202000000b0824000000081038800000000001081000003541220200000629884000000081300808000012807101000003100e2000000042908400000014532080000000824210000000324c1200000008081c40400000140488080000108031000000035041200
  | 26 => 0xb1024000000149314800000019205100000002040e202000006a0144040000115324808000022a609010000021002200000006a0144000000108320808000012a621000000035002200000008001440400001404248080000282621000000020040200000006081c400000011400880800001aa0510100000500c920200000a0a18404000010d008808000012a0310000000324c82000000040014404000014d424808000029086901000001500a200000006a10a40000001090288080000280869010000050508202
  | 27 => 0x6a024404000010c02880800002284010100000154c02000000064908400000011500880800001820310000000434c9202000008480440400000c4018800000018040101000003108420000000840044040000095104800000012a6010000000424c02020000060990400000001401880000001920710000000420c0202000004a98040400000c4100800000021a601010000025412202000008090040400000d40088080000292809010000032002202000002a81c40000001413248080000182841010000010006200
  | 28 => 0x8a1024040000144204800000018a60900000001040a200000008a900404000010803880800002180110100000054122020000060902400000014131480000002026490100000504c8200000004280c40000000850288000000228051010000035406200000006a0804000000085008800000021a09101000004540a202000006488240000000c1310800000022a641010000021480200000006000c40000000c5300800000029260900000003248020200000800044040000109304808000022a40901000003000a200
  | 29 => 0xa09084000000114324808000019260100000003200220000000a4a18404000008140080800001926090100000058c020000000608804000000016424808000021a40901000003200620000000808144040000016420808000028042900000002500e2000000060804404000001610080000001aa401010000030480202000000b20040400000c40288000000200091010000043501202000000b10a4000000095100800000010009101000002501220200000600044000000109048808000028264101000003040a202
  | 30 => 0x649024040000149434808000021a841010000043080202000006088240000000c910080000002004010100000404c820200000648244040000141424808000021a801010000042500202000000b1924040000145324800000019262900000004208020200000649024000000145304800000021240901000003240220200000a6a0240400000c930080800001824090100000324c4200000008001c404000014132480000001028410100000524c1202000008481c40400000c90288080000182429000000043081202
  | 31 => 0x102204000000021040000000008488100000000c11020000000190204000000030040800000008608100000000c81000000000182200000000020040800000008408100000000c9102000000001420000000003244000000000408800000000012102000000018a200000000002840800000000108000000000851000000000100200000000010040000000000708000000000061000000000202204000000010440000000000708100000424802020000080a10404000010d424808000019242900000004050c202
  | 32 => 0x1882000000000300400000000080081000000010d102
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x3005c0b00f02a050008130240440481001e0380280d01802c0500901001c030030040140000400600800800
  | 5, 1 => 0x4c0640b825048008098120460740a81e0440841001f0000680f01003a0200e00f00206c0d00b0360680c812
  | 5, 2 => 0x50014138220440240e821
  | 6, 0 => 0x8c02022844086108040410800fc1f03d0780ec1d0390700dc1b0350680cc190310600bc1702d0580ac15029
  | 6, 1 => 0xc017c2f05d0b816c2d0590b015c2b03a0aa150298520a21402784e09a130090480961280404809212424047
  | 6, 2 => 0xf2070268780ee1d83a8740841cc390710e01c03786e0da1b03586a0641a4340420ce104330650c818c31061
  | 6, 3 => 0x12c0204a8941262484889011e2384687c11822c450751122204388610a210418821022003f87e0fa1f03d87a
  | 6, 4 => 0x102a4540a214e104530a514828c2d8a21182801f8a10101d45005113e1f04f09d1042702689b1342644c097
  | 6, 5 => 0x1363005f88c0642f8578bd0902f05e089176020240ba1722e05b8b616a2d0598b21622c0578ae15a2b0558aa
  | 6, 6 => 0x172348090d11a033c6703c19a1b4188cc196328090c919031c2883f18c134628c41562200e02e1863085b0c1
  | 6, 7 => 0x1ce3980e0e51c8128718e21c2048700421be3786e81c1b82bc6d8da0fc364268d81ae3583d0d519a1346a0d3
  | 6, 8 => 0x1f80207d8fa19c3e47c0f71ec3d47a0d11e61147905400e020788f00b02d8778ee1da3b0758411d4108748e8
  | 6, 9 => 0xf8128868072180488590a2124208390620a26c5790405440c811011dc4007f8fe09a0487e84d06812009066
  | 6, 10 => 0x23c4744f04d0244708d8af0563848c0822344648c11722c0488a914226448889100dc2103790f0fe1085590e
  | 6, 11 => 0x1684b8968902584ac2692a2523fc0e1280b616c2692724c0fc0412524848c911210784804e0af23e1d44c812
  | 6, 12 => 0x840b89d93a1264e4211380824dc158cd26c4d4929342662c45787507e4c853131260190978121322b456841
  | 6, 13 => 0x19e33ca39460ee4a44c94528850ca10db192324a08072800ec1f8881100e45313f27c4f42c0082402fc2413c
  | 6, 14 => 0x2ac554aa1010240dca99522a2388379501c03807714f06e5388294d0fe5306c8412965286e949290020688d0
  | 6, 15 => 0x2225a8b496816c1201a1672cc594b21632c4584269602be020918f62bc574ae0e409856cad0d2010564ac157
  | 6, 16 => 0x18801c578af09e0488b1750e25d00e1732e41b8748412e2350511702de5b8b696c0945ac2c80801021c0e0af
  | 6, 17 => 0x1b21d8c017f2fc0ccbe8fb0941c84897c0dc3888a1190840a87117b2f44ac8e8422d45e4bc04e2ee1bcbb0ac
  | 6, 18 => 0x3161202c0930ea390c50e231230c2e008268620988e314461cc304a30a118c204d21c60c988ea3042d496981
  | 6, 19 => 0x25e65c1994c30e658ca9943265249b84832458cc89470ea640c784121401c578a21aa3dc0413f31c2a0c698c
  | 6, 20 => 0x34637c0e1a23421086715731e680cf86033c558230b933a2dc9180809a670a919b2a0540cd19929c6601c930
  | 6, 21 => 0x246c05304815e6bcd704835a390d61ab0746a82684d07e048d49a834e580d315f2be2bcd29a40582d87091d
  | 6, 22 => 0x33e6f8041bd100550de1bb30e6e8dc9b836e6d83c0760106d4da1b30e20207486616c164d91700104dcd882c
  | 6, 23 => 0x262718e297e2325f47d872262710041c328e624561c2382444041893806d8269bf0101203786f10e0202e04d
  | 6, 24 => 0x103881f9172564a0ab0c439c208e69201fe620e61cb1b43fc448d2108104211ca392438279c838e53027808
  | 6, 25 => 0x9a7587b8c31022bc170083aa7500e0a23a62303d875082748e88891e67401609b13273c9718d31a3dc04042
  | 6, 26 => 0x1b4288268893b81046b1db07c34c5c9363b4668b20611606149812f27c7642c0123b075cb381c324354628c4
  | 6, 27 => 0x14c79cf30d61f0794558e41c8190d58423c86a4409e309a7883d95109a784f01181ce77cb29a10647786f9dd
  | 6, 28 => 0x11e108fa84a3e80e8f995a21a6cc351f20b0108f88423e07bcd91ee1dc388f69ec0dc7acf50af0107a4409e8
  | 6, 29 => 0x220800ff8363247f8fe9c33f87ec4d8120647e8210423f27e0fb8a63827d85304d0106fcb10082704cc510ee
  | 6, 30 => 0x748341a9830102bc3711441882cd084d156339050b04128210388440c8150220309e808cd1220682b100841
  | 6, 31 => 0x78160430322648690ca182c812d0b92009a3510b17f1704f8718af06c8550a0604268483aa1114c84107a0e
  | 6, 32 => 0x3c2898efa254486fc9181210488d110124424d9101da1aa3387b85602487cc283f1323990f21d43886c6d84d
  | 6, 33 => 0x2ca7a5181641a28bd170b31e62b9168ab1dc8b07e15d45624c041e414c78cf1a2a0100b1148ab08439514227
  | 6, 34 => 0x82134041193e82d91c0300384611b9f246c8d488a342027bc4781c1c48ccf584134c538532323d4289189d8
  | 6, 35 => 0x3fc7f86e16a3fa021212412469011f8c609a02020a3e47a8f021042090108530b117e2311da3a2665051c841
  | 6, 36 => 0x5a1d8bf8a6410924270c015e8149b075490768510ac48e2b0268421443683224648a91069048078378e4a43
  | 6, 37 => 0x4a0388d215127e51c8d21349e4f92704226417526a4c41c838e497d0ea92c3720b3060481f8ea4944c42082e
  | 6, 38 => 0x30e3c52c8f72aa55026a581d80ed2ba560843a826a554a81b820a534a4638251104a21210b94a2704043702b
  | 6, 39 => 0x4c48a0b211c01048c840af4c24013025f22c128710af4bc0708c25d4422092e0d51aa0212d8451ee3dd2d0a2
  | 6, 40 => 0xb69b895a6d08446d361c72329aca711f3b0109352691489a133937348704328a64cc99469a6405e63d31899
  | 6, 41 => 0x3fc0c44504a00e2413a04815e2c4940bf024071398084e49c4918a026e0c02427025282c3aa6f0843504f259
  | 6, 42 => 0x14c4c54027f4909f93e9564f85f93d9373829e82102c1104953ca781a2600db14f0d00493ba7615e2653a8a6
  | 6, 43 => 0x266a2104a871a2930090a6450244492090b092c6904150c02045a85392a1141a0130e5f1412012344f82c281
  | 6, 44 => 0x520a3d4728d09a624271c51ee3dccea8c1a4a2c5784914ca28880354a2945449030381089f963084108a38dd
  | 6, 45 => 0x5300bc530e2010a5d4b2951565e08f0a61121b8cd9560ea4c4b51632101754a2930b2a488b0cc5223882104d
  | 6, 46 => 0x144204f38d653aa70530705365d84281c010a693607e0f439426841024135341670e41c14c9180da5b853264
  | 6, 47 => 0x2224c40387c144299529a6548108a39805465504ba7312a450092a23dca847186c0b8575501290f01f14fa9e
  | 6, 48 => 0xb0704ab2ab2fc2995527b010aa4f2a7a1560b53c0a8180344b82a854ea98b18681a238c5783f270020db093
  | 6, 49 => 0x240b4492b125681cc78ff14422d582af178ab81d2ad11048c79808558a042e27f
  | 7, 0 => 0x596b2964ac858eb1962ac4586b0960ac057eaf95eabc5760215d01c5661095cab856e0715b2b556804959ab2
  | 7, 1 => 0x5b8b6c0e0083feae56d0085b2ae5622d83c01d56b84d0b8b58090125aab5169ad25a2b4167ace136b35662b5
  | 7, 2 => 0x38bc1762ef5dcbb57609b5d6ba97489b5a8ba173ae656ab95722e3580b8970ae057ab016581256eb7d6f2dd
  | 7, 3 => 0x5f2b7c0e2cf58c2997c2f75ecbd4092f40102bd5c9630b8048092be5a21356b812010b98b1af35e4b8978812
  | 7, 4 => 0x608c0d812b5602c05790085d2c015f0415fe0497f2fd136ae17e012084aec0e0085f6b656d875024b517d2c1
  | 7, 5 => 0x61abfd76b0c5a8b157130b56ebb57f30a024c258430260ec19688080241095a8750b80480e2e1568b202e305
  | 7, 6 => 0x59ec5c2101c5762996a3165bec08092e30102bc04315628c4d892be62204804041600c4184b0f608c397eaf2
  | 7, 7 => 0x588c8d70841644c65652b4642c399016363e0496cad363cc318eb1c6360498d1870240718cb0406c0715f318
  | 7, 8 => 0x632bd99232d658cad612e7010b718232a0100217b3045bab1970b295acca1939ff6360499318764a1d5922e6
  | 7, 9 => 0x2402009337090cd82e335652cd199b3208461c092b460ab8c0e33166004997b2e0840203a87506c048042b4
  | 7, 10 => 0x608cf99eade6041d41b30b6780499dac063204963036674aecc4b196200fcb1acf0eace56e81c61ece17f8b6
  | 7, 11 => 0x606bfd792d468a61da201256862579b435feaf19730e5d2ba404342058d055b0485b4cad6b3406220499fad2
  | 7, 12 => 0x608d140934c61ac04212e906cc099e01c06cd2da52e966a0200900864ed240918766cd20040af68ec1168b46
  | 7, 13 => 0x5dabc84dab961cd21902be6a21d5a82bb672d3d6001c56e0200e0b667cbe0b1afd0ea049760af69cae59a34d
  | 7, 14 => 0x6b0d3589b57576c65ab2e95a0bad6cad66aa07180ac609ad51a9aec57cc99a92d0024ad58209b5d4b8989841
  | 7, 15 => 0x5d8b21a435e634af8092d46a8ad171012650d755a0a66b8d6d5c9630242bc26b5a56e26d6cb2a0101d45b359
  | 7, 16 => 0x6ceaf95c85c5b2d99b2b646c6d895ab61024b7c09306024b4d5a35763a0484db605a8bb1af8125b210969b32
  | 7, 17 => 0x6dab896b0425e40218f00862adb02130c65ab140436b6d4add6f33c6d20483ab6858eae55f07559083d812bb
  | 7, 18 => 0x6e6d04212d06820200435960a1d42081c03829971b7266edc5a50126dabd1b809b082c4db7b6e010d758709b
  | 7, 19 => 0x6f261d600756f0c95882ff024c64213512c6049bb808024ad59630c5e2dd9baaba638b84930af66c1d58bb74
  | 7, 20 => 0x24c11812d358cca571b7d5e604978ae556eb7dbe2cc6f6171bd2cf522d21ae041580104042fa576d3191323
  | 7, 21 => 0x84049812df656c3998041668d5d620126febb1a92e46fcbd98e83f0240217c0086440495f04216cb796a012
  | 7, 22 => 0x6a4b656f9896dac65712e25c6e116236e63cc6573812706c01c13815d4b3dc005c15eca5662f2666bc43a812
  | 7, 23 => 0x3858c20ae1588e04092c7582c740430f5c2ad57689b59004985b0b038b000e01257cbfdbd8366aec49c2b0e
  | 7, 24 => 0x61cc60092bd082d8176abd678bc5a99877140215b812024c5c092c6712e21c3b445b2d65a48af66e109c3302
  | 7, 25 => 0x14ce417734e5acb3dc7b34608d1004042568d21c7008010e35c60125bc10569b8b0eabc59d34162e1d5b1b2b
  | 7, 26 => 0x6a60700e2f5590b3d70b4357ce31bfb33024e499b2cd5e4b88160425682bd6981214ccddb730b6aed5595b91
  | 7, 27 => 0x5c2dd4578af14caf5ca81c010b2d9a357024b79692c867ed342433466aaf5a636e63cb64c3ad460a049ca393
  | 7, 28 => 0x5a8e65ba3445e4e60242dd604b7d99b98038bb00e352608021872b572eb45602c66f2b1c2e042084c41cb2d6
  | 7, 29 => 0x7361d5878126d6c841b2b556e109b4b3c6d2bb571b545f4dc4092b971ec7db20af572d1195075734b0009012
  | 7, 30 => 0x5fe61d69b425d4e35a534a688b595f39f0eae480909b5bec0857ad65e0d104db9e024cc97a36d73ae700e345
  | 7, 31 => 0xea1095bb2c742b21970af010adc930126a0bcd5f3275d8bbda281268ae8168042010bb5710367000b170ab4
  | 7, 32 => 0x74ce95d20087000d83aaeb5bead17d3836980497532359ed040401c6dab21bfba3024020093196bacadd12e7
  | 7, 33 => 0x5d8af9a9042024c1194b576fcd1404309010049c0ad3024b7d6833e6842bd632c36820216803674eda5aa345
  | 7, 34 => 0x752d15c1812622b385333e038b79598420380496336c6a80218eb815d207163afd70cd29d409b024cad68848
  | 7, 35 => 0x6ccbd5d841672c055ab4165626d7504206ccc9c3b74038ead93af3024ad1b98080eab79d52cd3fedada4163
  | 7, 36 => 0x5a8049a09f16b8d9c213ad57cd695bb1a038d719b80863261da037a758da1a9acb038d156a808024c6596b49
  | 7, 37 => 0x9ab6d83ac15a0af96b38c5bece9ac187084b89b817756ace95980861e1715ab565b6c2d6f81c024bc576b48
  | 7, 38 => 0x656ebdaf8a6620b01662d558cddc093097020499b812568b340e348722d05672de010b65d73055901d4042c7
  | 7, 39 => 0xeab300e008636cfcbbb085681d404334024dc16caf15e4b2c26adf65aca0932db61caec0e2e9024c41cc2c4
  | 7, 40 => 0x576cb15badb6eeb4db92d4762ae572842010bc18e302038aeda0ae3656d14530a601007191bb0024071a7b47
  | 7, 41 => 0x57ced18faea14c021643b36aa1715b341010d35661635e207193afc732bc5749876f2b1968abd764bb420812
  | 7, 42 => 0x58eb3d813a360e071da836742bb199b98572021d53b261ebfc57812312cf97fabd628ec19e81c038ad409042
  | 7, 43 => 0x67cb8567b3b6b6e8507ad30ea299872b763ceddb4b8357cde5db09b5bee817684d15ec797898757a049c6b8d
  | 7, 44 => 0x5c2e70c3ad0024021cc3b8720dc45b187010ecdaeb1c5dacd5a532d66eb51d4ad1598d6dd239b024dfd93989
  | 7, 45 => 0x628ee56a36c56a2d82107571a108092df720020040086d0bb559b4c682add83842628b79c4812684b51a4b48
  | 7, 46 => 0x75604977b276e6cb15f2c5776c08092d95f4b899781c770ea5bd2df5e6ee8092d3682e7c04008656299a3b75
  | 7, 47 => 0x5c2b895baec6b8071b730e5e2de96336869ee45a72c314cdd95a39e0b8120162de57aaf4092f05900d80e2db
  | 7, 48 => 0x24e4d5a2cf090b8c092d230ebc5752c8598d99d5ab96f6049aeab5778d5820ab45accb5662d8024d201b3ad
  | 7, 49 => 0x57e071c2baf61c108f8ae1024624b1b0b5a8e8974acf010af56b3815bc1d56204d57a021a2bbd59a0d9683b5
  | 7, 50 => 0x380717081c6e004974ad6682b680434f576bb5d6b0c652120042c657ac1161812084db55a3be69c2996dacb
  | 7, 51 => 0x5d2c05babb25be1082101256ee8974abc6ee071a38a6644b4dd82b4024b6195b4568adc55a008084b6ddfab5
  | 7, 52 => 0x24021e0b41010d15a40120ead398d30f06c0b1a38125e80d9752cf010c6578b4956ab5d7e348038d01e02d4
  | 7, 53 => 0x71ab18093125a01044dae165a105832ee602b6424048010c3d880a601004993812010d7d78ae9628a441b2d3
  | 7, 54 => 0x5b6af96cbb6770d04093155ea021d08420242998f31e010bc58d8085acd1426aed5d2299ae2df6000495f2ea
  | 7, 55 => 0x748e6c0e2ce566e200433e57cd8c3a9f15761055e0af024c8195b5b59ec5d5e82c57ab215a00875204962012
  | 7, 56 => 0x584aed78977670b65643985a8cc170b2b5c4bc4c3812636e995f38d5bcf098f012730071ce2e2084b8c042d1
  | 7, 57 => 0x10d017930275c1d5679896f8cb56ab2702410971b41682e69d2b0a688d80b1812602b41c73745acaf9c4b69
  | 7, 58 => 0x5c6ae9872ec59aadd70ba45beb6d07ae60ea58c093b4038f11592cc73ed1dae812766b515ab4a67cd95e1841
  | 7, 59 => 0x5941357481209abb4212d174ad21c8041024bbd9f01261ecb0c3aff63cd2d5bb7e024eed8139b682f143ab75
  | 7, 60 => 0x5d4048213b1682071d02ff6f4b51d22c8598071872d45c4049489635b2c25baac65c861dbd81c082c795cb0b
  | 7, 61 => 0x58cd98090a60380496a0755d0b2009302010b7d5f01c61ab81e3ad6690b884dbc6024ba56f1875a2cf96e2ff
  | 7, 62 => 0x6981095aadf598c9d872e30242bc0e07557acf9602f615ec796dad3692bfd71abb024cf4c3b030eaad03a81c
  | 7, 63 => 0x2458dd034a65af29713be69eaf9bdabf690071a6abb024c158caff312021e4abe14c10409302024f21a6b0d
  | 7, 64 => 0x590d402e339024e499f01276caedb401c024c39812b815ebf857ac8038cf9e58366aeaf96dac0010b51aaabb
  | 7, 65 => 0x5d62bd7eb75024b2020bc26aeb0dabba259cb400e00861c021b7008612c21bebcd5d2d9186ac759e021e601c
  | 7, 66 => 0x69caf81b2df41ef080e2c76d40480901279c0716b0085d4ea96fb2b624b1969ae12ee0482e04201010404340
  | 7, 67 => 0x58b4c20b1d588d5db68126a4ef1a23cf568bcc3aae574ab9d67a91024dfdb72ed0902bc090125b0d15a2b4b
  | 7, 68 => 0x636d1457ae6766c981b0125d4cf9e82ea576b403ab9961cdc40e0125beaf9903986ba171b0012580aec042d1
  | 7, 69 => 0x6b8c9d7f8080100b00e2b4598c38211f13e2b500e3af084f458bb0f024b580434468aec18201c5e8ca193836
  | 7, 70 => 0xb8b401b1e06320496e841740b05813540b8b0961012024ba421348010b7d5db3b5e2071e13045e26256f81c
  | 7, 71 => 0x590c698cbd26f2ebc5b01c78eaf963ae7700b8d8704271aecc532c45c258c042c6608109b1ac6038cad75036
  | 7, 72 => 0x5c6af5d6808588db80e3ca5e202026bd35b6d503ab43682d058ebb46f6ba55f32e024b415d836058b8587ad8
  | 7, 73 => 0x24049a08af798e61ea2b45980d8093235fead01b3a5632f29610085a810995ba4084109712d66b429969b01
  | 7, 74 => 0x6a2ad16f3cc57ae94043185d4d41b5b0278ed0559012696add78af8682b495ebae6d2d2d8e96360a10995317
  | 7, 75 => 0x63c2bdaa2b75c6af983b0360602167875038f4188012664b59712d473ec09cd331638c05b42cf010c1026b59
  | 7, 76 => 0x10d35ddae16b0e4420b90612b4d870087aa071c8ae15980480420f5ca2995b2d9718acd75b3e61c298092c8
  | 7, 77 => 0x5c60216637a024da0532cf5fc1099f31e760e301b008590bb40e301024c65672e95d8f29d730506ccc0092db
  | 7, 78 => 0x5861717fade602049beaf263ebb1a2b22024b2171a0f7aef3004321010b7d882fa572b31683c96dcb4c20bd6
  | 7, 79 => 0x5ca0fd8132157ccb03aad661e048b1812576ce9aebd9572b355f01c66a26d9b32a75eb198db937b0f0cbbba0
  | 7, 80 => 0x10d204dacb750ba009012664071d2b0064ead19f3250b8c35792d95d8d2d5bad8682dc979b1e762bb56f01c
  | 7, 81 => 0x14cd155ab1d5be0701b3376560719fbb15da0495daea5fecf57e012786ef0092b909a0480930e5900203ab59
  | 7, 82 => 0x5c4c396fadb7a0b01c9b295d861c20ad7656c500901c670021790425c6afdd1ab6024ce44d84109004809345
  | 7, 83 => 0x572f1d9f2f1084b440e3875641099b8125720202e2be674af56b3da70e0200e3802c6df8092ec024af59dabf
  | 7, 84 => 0x136c6da42bf5d20716401270ed9183836656ecc042fd024c7569ad45daac98232958c0217b34959eded5a048
  | 7, 85 => 0x604c6db1812712c6026aed7b8f6d630af038c502e36b5bcf4dc42d00ea12169ad66b4b3cf02ff63ad25c82c2
  | 7, 86 => 0x2429974b6a5e4e3d8c875010299eb81261eca5cc3d4580ba02138e75e1081b0125c2f380e3307480480e05c
  | 7, 87 => 0x5ccc09b1b02734780212bd602c059bab35f2d65ebadb09a049a4012010dadac0af07eb3187291682d0576aff
  | 7, 88 => 0x576b495f33e6e6e45832ea61c02009042084d816a2bb024ef173ae07181099a8a6728b69d036c618db5e8333
  | 7, 89 => 0x84af5848420b8c7567b27606b6c21301602efd8207563acd16fb0c038e21918365bcb299a3de30e021eeabe
  | 7, 90 => 0x10d15a2b22010f81be2c669e021ebaf206cd11b6b8e0eaf7c57adc038b316f0756f4ed190bc462af18932ff
  | 7, 91 => 0x5acc3d5a319024c88093af5dab940e3010eacd9822ff57ee7969bbf56a2bdc63016a8b0d68ba3668b39ccae1
  | 7, 92 => 0x61cd9991b7969ec500934d666e8c042b75feae5ca3b35b2c3569ad86d626d67b416820480434d58cc781b3b0
  | 7, 93 => 0x5dcf4d0781c66eadd5a31e0381d58c81c608c64043042c6f0d70ae80580215a2ed58cd38043d25acb240e328
  | 7, 94 => 0x3febd4092f216caf9f13760ea02020ae6612b8d8000858e07193b345680216c8125bcd90042d95daf858f3a7
  | 7, 95 => 0x566c4588b6306c0498102c0eaca9673192c6021a80080eaf2d7932a56e625762d357cef9683375faee1c32ff
  | 7, 96 => 0x61ce416cae965cc9d6a0b66ecb4192b07024c75993a65c6cf9b50af5c6e700e036754d25a42b9574ce9d6379
  | 7, 97 => 0x722f79ad2be5d8105f20425e4b59d3ad36700216883f57a58d8a2c80ea135761635e6c7df1abb5d2bfd6fac6
  | 7, 98 => 0x2d414ccf95cb92570d203ab5867c07181075
  | 8, 0 => 0x7defd1f4812084fb9f9be77e4049f2bf17d2fa1f83ee7da109f63e67defb9f6bec7d6fa9f4be87cef99f2875
  | 8, 1 => 0x24fa5fe3fb7e8fe9f73f37d4fa4093e67f2fb9f5bf87d2049f48127eefb4090087d21d5f53f67d6fd5f83e5
  | 8, 2 => 0x7d2f99fe3f67d0cb5fb3fb024cb5f63e6024fe5f43fa7daff596bf87ec109fd3eb7d0049fd3fa7d4cb4093eb
  | 8, 3 => 0x10049f73f37d2049fa3eb010fa5f5be67d8fcdfbbff024fb5f532d084fa5ffbf37daff8093fa7f4049f6be5
  | 8, 4 => 0x7d0ff1f6beb7d2049f83f47e4ff9ffbf87e1001f43fe7d2fa1fe3ea7cefa5f60120eaffdf5be87f6109ffbed
  | 8, 5 => 0x7dcfddf83ed804fba013f07ecfa1f5c020eb005f4bf27dafc03abf37fef99fa0427cefd196bf07e4fb9f83fe
  | 8, 6 => 0x7d2cb5f60427e4fa1fd32d7e6049fd3eb7f4fe9f4bfe7e0fb8214027dafcdf9be8024fda013fa7dcfddf5bec
  | 8, 7 => 0x241d6010127defc9f40757f0fddfd3e57ccf95fabe97fcfcdf53f87d6cb5f2bee7ee049fc8757daf95fcb2d
  | 8, 8 => 0x7cefedf3bed024fd5ff4007d0fcdfdbe57d6ff2013ff010f9dfa3f37f6fadfa81c65afb03abf865a109f43f3
  | 8, 9 => 0x7f6fb9f5bf07f4fba01c017eeff1f70127f0fa5f3bea806ffe003f17dcfc80e3f37e500df4c007f7009f6bff
  | 8, 10 => 0x7e4fc1f83f165afb5fc3e87eefbdf3bf1802fa1ff3eb038fc1f34007e0fcdfeb2d804fddff3f17dafbe00bfe
  | 8, 11 => 0x7f1009f340365afe596bf27e61d5f48127f4f99f43f97f4fb5f832d807005f7bf37dc1d4093f17f4fb9f7812
  | 8, 12 => 0x7e4fb9f4bef7fef940e3ed0240483abe57e8fcdf581c7cb00df88080241d5fa3e97f2fb9f33e765af9409012
  | 8, 13 => 0x24fa5f68087eafd8093ef7e0fee000127cafe201bed7cafd5f4bf27d2049f8beb7feffdfab2d7f2ff8093e8
  | 8, 14 => 0x7d4ff1f2be87f4fedfabef7e0ff5f53f0084fc5f83ed7f9009f98127e0ff9f43ea7cefcdfe008800f980e3f0
  | 8, 15 => 0x7f8049fb3fe7e70003abee7d2ff4090127fa1d40401280610a00bfa7da04a003f0038fa5f832d7d6fbdf33fd
  | 8, 16 => 0x10cb5f40127fcf95f7bf37e8fb0213ff7d4fa196be97e3005febf8802fcc093e97e4fd5f732d7dc07196bed
  | 8, 17 => 0x7e4fc1f9bed7f4fc83abe87d8048093fd7eef95f53fe806fb1f6be8024f95f2bf2010fb9f8c027d8fe596be9
  | 8, 18 => 0x802fae013f87d4049f6bf67eafedf2bfb025002003eb024fc00e3f0084fda013f3806049fd8127f4fe601808
  | 8, 19 => 0x7f100600be57ec1d5f9012010049fabfc7da072008127fcfbdf9bec801005f73eb024fcdfb4000eb002013f1
  | 8, 20 => 0x7e6fb9fcbe5038fcdfbbf47fb009fb8127fefc9f5bfc7f0fb5f98427cb00c093ea7ceff8213ec7f4cb4093fd
  | 8, 21 => 0x7f4fa0044037caf9421400800fa0090127de108210127e8f94043fb804fe601bf97d6109f60127ecfc5fa3f7
  | 8, 22 => 0x7dcfadf7bf67dafa1fdbf87d6fd5f3bf565afc5f64017f41d5f9bef7f4fa9fbbf6038fd5f5bfa7fafc5fa3f8
  | 8, 23 => 0x806fadfc8087d0ff5f3bfd7e4049ffbf67d4049f5be67f8ff5f6bfc08500df43ed7d6fe9f9bf77ee049fe3e8
  | 8, 24 => 0x7e2fddf3be6
  | 9, 0 => 0x750ea1d4210420841d43a8750841083a8750841083a8420841d43a8750ea1d421042
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 1000003 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_61 roots_61 9 s ws hint
  | 1 => checkCutEntry dom_59 roots_59 6 s ws hint
  | 2 => checkCutEntry dom_31 roots_31 9 s ws hint
  | 3 => checkCutEntry dom_47 roots_47 6 s ws hint
  | 4 => checkCutEntry dom_55 roots_55 7 s ws hint
  | 5 => checkCutEntry dom_23 roots_23 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 11 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 1000003 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 1000003 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 1000003 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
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
private theorem z5_64 : ∀ i, 64 ≤ i → i < 75 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 64 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 75 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64)))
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
private theorem z6_928 : ∀ i, 928 ≤ i → i < 943 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 928 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 943 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split z6_112 (range_split z6_128 z6_144)) (range_split (range_split z6_160 z6_176) (range_split z6_192 z6_208)))) (range_split (range_split (range_split z6_224 (range_split z6_240 z6_256)) (range_split (range_split z6_272 z6_288) (range_split z6_304 z6_320))) (range_split (range_split (range_split z6_336 z6_352) (range_split z6_368 z6_384)) (range_split (range_split z6_400 z6_416) (range_split z6_432 z6_448))))) (range_split (range_split (range_split (range_split z6_464 (range_split z6_480 z6_496)) (range_split (range_split z6_512 z6_528) (range_split z6_544 z6_560))) (range_split (range_split (range_split z6_576 z6_592) (range_split z6_608 z6_624)) (range_split (range_split z6_640 z6_656) (range_split z6_672 z6_688)))) (range_split (range_split (range_split z6_704 (range_split z6_720 z6_736)) (range_split (range_split z6_752 z6_768) (range_split z6_784 z6_800))) (range_split (range_split (range_split z6_816 z6_832) (range_split z6_848 z6_864)) (range_split (range_split z6_880 z6_896) (range_split z6_912 z6_928))))))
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
private theorem z7_1376 : ∀ i, 1376 ≤ i → i < 1383 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 1376 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1383 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 (range_split z7_256 z7_272)) (range_split z7_288 (range_split z7_304 z7_320))))) (range_split (range_split (range_split (range_split z7_336 z7_352) (range_split z7_368 (range_split z7_384 z7_400))) (range_split (range_split z7_416 (range_split z7_432 z7_448)) (range_split z7_464 (range_split z7_480 z7_496)))) (range_split (range_split (range_split z7_512 z7_528) (range_split z7_544 (range_split z7_560 z7_576))) (range_split (range_split z7_592 (range_split z7_608 z7_624)) (range_split z7_640 (range_split z7_656 z7_672)))))) (range_split (range_split (range_split (range_split (range_split z7_688 z7_704) (range_split z7_720 (range_split z7_736 z7_752))) (range_split (range_split z7_768 (range_split z7_784 z7_800)) (range_split z7_816 (range_split z7_832 z7_848)))) (range_split (range_split (range_split z7_864 z7_880) (range_split z7_896 (range_split z7_912 z7_928))) (range_split (range_split z7_944 (range_split z7_960 z7_976)) (range_split z7_992 (range_split z7_1008 z7_1024))))) (range_split (range_split (range_split (range_split z7_1040 z7_1056) (range_split z7_1072 (range_split z7_1088 z7_1104))) (range_split (range_split z7_1120 (range_split z7_1136 z7_1152)) (range_split z7_1168 (range_split z7_1184 z7_1200)))) (range_split (range_split (range_split z7_1216 z7_1232) (range_split z7_1248 (range_split z7_1264 z7_1280))) (range_split (range_split z7_1296 (range_split z7_1312 z7_1328)) (range_split z7_1344 (range_split z7_1360 z7_1376)))))))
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
private theorem z8_320 : ∀ i, 320 ≤ i → i < 331 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 11 320 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 331 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 z8_96) (range_split z8_112 (range_split z8_128 z8_144)))) (range_split (range_split (range_split z8_160 z8_176) (range_split z8_192 (range_split z8_208 z8_224))) (range_split (range_split z8_240 (range_split z8_256 z8_272)) (range_split z8_288 (range_split z8_304 z8_320)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 21 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 5 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 21 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 6 → Bool) : Bool := (12370165519509299200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [4, 7]⟩, ⟨.not, [6]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [10, 0]⟩, ⟨.not, [11]⟩, ⟨.or, [5, 13]⟩, ⟨.and, [14, 8]⟩, ⟨.and, [12, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_128757__k11_aux

theorem PEqualNP.Outside.V_meta_128757__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12370165519509299200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12370165519509299200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128757__k11_aux.upper, PEqualNP.Outside.V_meta_128757__k11_aux.lower⟩
