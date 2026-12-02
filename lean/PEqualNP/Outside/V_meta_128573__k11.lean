import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128573__k11_aux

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

def dom_19 : Nat := 0xf000f
def goal_19 : Nat := 0x3333111133331111333311113333111133331111333311113333111133331111
def roots_19 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0]

def dom_21 : Nat := 0x330033
def goal_21 : Nat := 0xafaf0505afaf0505afaf0505afaf0505afaf0505afaf0505afaf0505afaf0505
def roots_21 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_49 : Nat := 0x3000300030003
def goal_49 : Nat := 0x55555555ffff555555555555ffff555555555555ffff555555555555ffff5555
def roots_49 : List Nat := [xs256.getD 0 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0xa3a30101a3a30101a3a30101a3a30101a3a30101a3a30101a3a30101a3a30101
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0x1111111133331111111111113333111111111111333311111111111133331111
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_53 : Nat := 0x33003300330033
def goal_53 : Nat := 0xa5a50505afaf0505a5a50505afaf0505a5a50505afaf0505a5a50505afaf0505
def roots_53 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_57 : Nat := 0x303030303030303
def goal_57 : Nat := 0x55550055ffff555555550055ffff555555550055ffff555555550055ffff5555
def roots_57 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0x3333003333333333333300333333333333330033333333333333003333333333
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xff0f000f0f0f0f0fff0f000f0f0f0f0fff0f000f0f0f0f0fff0f000f0f0f0f0f
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xa1a10101a3a30101a1a10101a3a30101a1a10101a3a30101a1a10101a3a30101
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0x1111001133331111111100113333111111110011333311111111001133331111
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xf5a50005afaf0505f5a50005afaf0505f5a50005afaf0505f5a50005afaf0505
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xf303000303030303f303000303030303f303000303030303f303000303030303
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xf1a10001a3a30101f1a10001a3a30101f1a10001a3a30101f1a10001a3a30101
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_19
def pairsG : List (Nat × Nat) := [(1, 0), (2, 0), (1, 17), (18, 16), (19, 17)]
def r1sG : List Nat := [1, 2, 1, 18, 19]
def r2sG : List Nat := [0, 0, 17, 16, 17]
def mpG : Nat := 0x1f
def pool6G : List Nat := [20972644073472]
def xsM : List Nat := roots_19.map (· &&& dom_19)
def goalM : Nat := goal_19 &&& dom_19
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x2468194f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0000c000ca000a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 20 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x6355
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7014
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 5 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 5 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_19 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_19 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_19 goalM u ys) : RunD dom_19 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_19 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_19 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_19 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_19 roots_19 goal_19 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_19 goal_19 := by
    have h0 : isConstB dom_19 goal_19 = false := by decide +kernel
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

end S_19

theorem low_19 : Lower dom_19 roots_19 goal_19 4 := S_19.noCircuit

namespace S_21
def pairsG : List (Nat × Nat) := [(1, 0), (4, 0), (1, 17), (5, 21), (20, 16), (20, 21)]
def r1sG : List Nat := [1, 4, 1, 5, 20, 20]
def r2sG : List Nat := [0, 0, 17, 21, 16, 21]
def mpG : Nat := 0x3f
def pool6G : List Nat := [5519116861440]
def xsM : List Nat := roots_21.map (· &&& dom_21)
def goalM : Nat := goal_21 &&& dom_21
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xda66e057
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x330000c000c220022
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 22 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30e8d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ca2c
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_21 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_21 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_21 goalM u ys) : RunD dom_21 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_21 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_21 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_21 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_21 roots_21 goal_21 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_21 goal_21 := by
    have h0 : isConstB dom_21 goal_21 = false := by decide +kernel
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

end S_21

theorem low_21 : Lower dom_21 roots_21 goal_21 4 := S_21.noCircuit

namespace S_49
def pairsG : List (Nat × Nat) := [(1, 0), (1, 17), (49, 17), (33, 32), (49, 48)]
def r1sG : List Nat := [1, 1, 49, 33, 49]
def r2sG : List Nat := [0, 17, 17, 32, 48]
def mpG : Nat := 0x1f
def pool6G : List Nat := [54087345242112]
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
  | 0, 0 => 0x729f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x62c6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 5 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 5 (i % 8)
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

namespace S_23
def pairsG : List (Nat × Nat) := [(1, 0), (2, 0), (4, 0), (1, 17), (5, 21), (7, 23), (18, 16), (20, 16), (19, 17), (19, 23), (20, 21), (22, 23)]
def r1sG : List Nat := [1, 2, 4, 1, 5, 7, 18, 20, 19, 19, 20, 22]
def r2sG : List Nat := [0, 0, 0, 17, 21, 23, 16, 16, 17, 23, 21, 23]
def mpG : Nat := 0xfff
def pool6G : List Nat := [7726763606016]
def xsM : List Nat := roots_23.map (· &&& dom_23)
def goalM : Nat := goal_23 &&& dom_23
def NN : Nat → Nat
  | 4 => 25
  | 5 => 16
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfe74e93bf62a832ae53aeb59dfd5357fd9968e05d4cec84bd3bc31eccce452a2c1fe05fca44b68b7a22b9b5399755cc987f6a35c785844d07638776c6cb5a80a5885da2754cfea2f502cfae04a4deaba435130c242317f00319304d213e0678d11c09a29
  | 5, 0 => 0xfe4b2921d3bc31ecd0b7ba92cb05f362c2772336be8db99ab98739f5a7c90e058a1670c087f6a35c6de027f76874ab8064332150521f5dd5435130c21475c3a9
  | 6, 0 => 0xb98739f5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5500ff330033aa00aa0f000ff000f0cc00cc5500550000ff
  | 0, 1 => 0xaaff0055030003ff0000fc00fcee00eeaa0000ee0000
  | 0, 2 => 0xff00f0ff00ccfa00faff00aafa0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x11524418921462c61460c414614c4460c26460cad460824458ca041a84941a0454188a04188a74194c04114804188204
  | 4, 0, 1 => 0x70c45490c49458ca9488c49480c454188af4188a9470c414195264
  | 5, 0, 0 => 0x60c454a80622a528c188aa062c65460d422ab16311540c188a8060ca64030452201831051831140ac90c4559b0622ac58311540311408c188a15
  | 6, 0, 0 => 0x60c454
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 24 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcff49d33934bcb4b62cc603f
  | 0, 1 => 0x39fc6009fc0ff6b7b300b40
  | 0, 2 => 0xff4fe2fbdff9f80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc75dff381cfe30a200c7007
  | 0, 1 => 0xfff1cfff8e30f38f38f38
  | 0, 2 => 0xff8ff8f38ff8f38
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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
  | 4 => 14
  | 5 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfadbc351e9ec2b80e6987c1acb05f362b98739f5a7c90e059b952a2d8c6174138a1670c08146712d6784440e4ba2125c41ed9eeb17eb0134
  | 5, 0 => 0xe75ece4ebf0ce86eb9049c2f9b50d43d9907ccfb89d416e1155da402
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x317
  | 5, 0 => 0x39
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_19 roots_19 4 s ws hint
  | 1 => checkCutEntry dom_21 roots_21 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_19 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_21 _ hc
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
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 25 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 25 → Z 4 i = true := (range_split z4_0 z4_16)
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
  scr dom_23 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_23 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_23 roots_23 goal_23 7 := by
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

theorem low_23 : Lower dom_23 roots_23 goal_23 7 := S_23.noCircuit

theorem low_51 : Lower dom_51 roots_51 goal_51 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc000c000c000c, 0, 2)] (by decide +kernel) (by decide +kernel) low_49

namespace S_53
def pairsG : List (Nat × Nat) := [(1, 0), (4, 0), (1, 17), (5, 21), (20, 16), (49, 17), (20, 21), (33, 32), (36, 32), (37, 53), (49, 48), (52, 48), (49, 53), (52, 53)]
def r1sG : List Nat := [1, 4, 1, 5, 20, 49, 20, 33, 36, 37, 49, 52, 49, 52]
def r2sG : List Nat := [0, 0, 17, 21, 16, 17, 21, 32, 32, 53, 48, 48, 53, 53]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [40841464774656]
def xsM : List Nat := roots_53.map (· &&& dom_53)
def goalM : Nat := goal_53 &&& dom_53
def NN : Nat → Nat
  | 3 => 1
  | 4 => 43
  | 5 => 18
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x81969432
  | 4, 0 => 0xfe6782ecfbba17ddf46e76c0e65f8159e01df5ebd6b593fad5d1a2dccf3b81b7cf1e7bb9ca5bdc34c5d3f559c3d1acaeb2bfd3bdb0a522adaa9901a39f1a1b899f0353f5975316889736108a89e5cddf898dd90f88912ead7a4bc2d077ec0a57701ec6ec614fedcf5d0f42e951fd62b0506ce5204b6d743148d15fec43a030c640f5afb83fa7c17f3cab8c5639fd013c2b92d55b2ae61912296782a022d1617b11b997b0103d083802503902
  | 5, 0 => 0xe28df28bdd81e049d6ebbf249f0353f58c308bbb8ae29d8277ec0a576f7e33ba64bf8056531db19e4e565e094b6d74314b506e3343ca2f9142547b26218c661015d5e5000617c059
  | 6, 0 => 0x531db19e
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x440044004400440000000030003cc00000000000300030003000300000cc000000cf3000000330000c000c000c800ca2002200220022
  | 0, 1 => 0x880000008800033001100330011cc00c000c000c000000002200228800880000000330033000000000c000c000c000f3003300110011
  | 0, 2 => 0x880088008000833003300000033cc00cc00c000c32003200300030cc000000c000000000000330033cc008800cc008b2003200320032
  | 0, 3 => 0xcc00cc0088008b3003000330030cc0000008800000002200000022880000000000000000000330000c8000000c800011003300110033
  | 0, 4 => 0x33003300330000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x20403
  | 4, 0, 0 => 0x842c74094100428400f409310041003d2429110f429010f428e1004342100408400c41002c3408510742821c94202107408400641440034
  | 4, 0, 1 => 0x2841c34284018454210740840174584003428210742843c740841d240802c94544003428e1074582100428400341000d24085009454400f4
  | 4, 0, 2 => 0x1002cf4280243429d100428401c41003db408401a414400f42803c94080252429910042021004
  | 5, 0, 0 => 0xa08025002821074291084014a090100500a1000d2028210050150840100282100454a084014028400f4002100491f28210052821000d4a78210052821003d4008400b4
  | 5, 0, 1 => 0x2821001d400851004
  | 6, 0, 0 => 0x2821004
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 54 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xa548005f082b5a0e3fc70ad7d6ad
  | 0, 1 => 0x5083d72fde800d5a83fa05297ff2
  | 0, 2 => 0x5aa3fafffebffaf1c005ffbf7fff
  | 0, 3 => 0xfeb7f7af08028d5080050f1c2bdf
  | 0, 4 => 0x3ff0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x364c037f803248060fe7cc9b326c
  | 0, 1 => 0xc9b3ffff92006cc803f8036dff93
  | 0, 2 => 0xc923f83ff23248f92007ff9f326c
  | 0, 3 => 0xffb3e7cf9b0000c80007cc9b0d93
  | 0, 4 => 0x3ffc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 33 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 33 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 33 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 33 then wireAt i else 0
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
  | 4 => 20
  | 5 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf66b4e06ed66e698e88d8ddce7ce3358dd81e049d6ebbf24c0632a3bb4259e4ab3399fb69c7b160e828c9c256e3fb4f364bf8056600260f0531db19e4b506e33447c45c43fdbe7602f79f1960617c059
  | 5, 0 => 0xefae9e0cc718bdfca9f456bea7355e989c09c6a734e74be6327f83aa
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0xdaf13
  | 5, 0 => 0x62
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_49 roots_49 4 s ws hint
  | 1 => checkCutEntry dom_21 roots_21 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_49 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_21 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_53 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_53 goalM u ys) : RunD dom_53 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_53 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_32 : ∀ i, 32 ≤ i → i < 43 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 11 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 43 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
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
  scr dom_53 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_53 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_53 roots_53 goal_53 7 := by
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

theorem low_53 : Lower dom_53 roots_53 goal_53 7 := S_53.noCircuit

namespace S_57
def pairsG : List (Nat × Nat) := [(1, 0), (1, 17), (9, 8), (40, 8), (9, 25), (49, 17), (57, 25), (33, 32), (40, 32), (40, 56), (49, 48), (57, 56)]
def r1sG : List Nat := [1, 1, 9, 40, 9, 49, 57, 33, 40, 40, 49, 57]
def r2sG : List Nat := [0, 17, 8, 8, 25, 17, 25, 32, 32, 56, 48, 56]
def mpG : Nat := 0xfff
def pool6G : List Nat := [44020079794440]
def xsM : List Nat := roots_57.map (· &&& dom_57)
def goalM : Nat := goal_57 &&& dom_57
def NN : Nat → Nat
  | 3 => 16
  | 4 => 50
  | 5 => 20
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xee4d692ede1355edc7ba0ac3c26eae71bfb41c87963b9a17871740ad85ae2de184dd0764816e340a4b2a4ba2471da9d61da5cd681396ccf50781d486030960bf
  | 4, 0 => 0xfda35008fb915722f3edef73ed15e3d2e4a64680e02f75c2e0288d13da54353fd01b7e88cf6d1287c817d58bc192651bbc812eccba134ac2b26e0bb1b20b5675b104f8e5abf3c296a80497a8963b9a17944d1fd1931146697ccd592b7b5daf1378c0993b7881801575daf61a73fac0c672f929eb6ee98a77690dfad06201795e5d8aa8a05b0498f658808e9a5686e68052a84eaf51ef252d4d996be24c74ab374928fb773c169af33aad882732d89f8a310c27292a8e7b961b76567b1396ccf5128a9dd0108f33c3
  | 5, 0 => 0xfda35008ed8a1f23e4690f30e2441e89e0a8eabec7c704b3c192651bbc812eccb301d67b861926d87e4193966d2d5b4b690dfad05ffe5a235e26d8184c0dfc714b3af45d3aad88272f6cb8210b8640c6
  | 6, 0 => 0x4b3af45d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c0000000303000303030000c0c00000c0c0003020302000000004040404040404070303000000000080808080808080800030300000303
  | 0, 1 => 0xc080c080808080a02020200000000c0c00040c0c000702000003020000c0c0c000c0c000303000000000000c0c0c080000000302030000000000
  | 0, 2 => 0xc0c0c000c0c0c0303030302020202c000c000c000c030003000000000000000000c0c0c0c00030200000302000000c0c0c0c0c01000103030303
  | 0, 3 => 0xc0c0000080800030303020303030200c000c000c000c00000300000003c000c000c0c0c0f0203020302030200400040004000702030203000300
  | 0, 4 => 0x80800000808000003000300000000c080c000c080c030303000300030040004000400040000030000000300c0c0c0c0c0c000303020203030000
  | 0, 5 => 0xc0c0c0c0c000c0303020203030202
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x1c148c5051314140c53ce31cd04c5101310c04c404030850ccb281324504c520131c604c214131440cc20403
  | 4, 0, 0 => 0x1d7040415a10141de14141c50dd41d404041c505c41c56c141cc54141d504041c568341c505941c560145c50534002141358554e41540534
  | 4, 0, 1 => 0x1e4141400510131c53c1414175341c50e345c214141cb14141c1022484a541415a05341e054141550d341d714141c2141408554141df5414
  | 4, 0, 2 => 0x14a501454101341c5101414454141e856741d714341c174041c550341c506641c568141c554341c594141da301415404e41da04041d50c04
  | 4, 0, 3 => 0x155053415b0534
  | 5, 0, 0 => 0x71417507155040500715a05001c554341d715505691c554151c55419d611c554150075c50507a0554150071540507155053500715505001d504041c5295054715a5415
  | 5, 0, 1 => 0x55414d0715504e558715505471550435
  | 6, 0, 0 => 0x1c55414
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 58 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfe8ce0c60fe8308f68cf739f
  | 0, 1 => 0xfffce0c60c60f68c60fe8f68
  | 0, 2 => 0xf7cfffb5cb4801739f097017
  | 0, 3 => 0xc60fff4a3083b5ffff000ffc
  | 0, 4 => 0xc604a0f7cf7c30831cfe8ce0
  | 0, 5 => 0xffccf7
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf80ff2e72a00f8de0007218d
  | 0, 1 => 0xa72000ff3a72e72e00e00a00
  | 0, 2 => 0xe7eff2a5ca0007f00c1ff5ff
  | 0, 3 => 0xe72e7e5a3181a7fa7e581a5c
  | 0, 4 => 0x72580a7ee5ca0c00cff2e72
  | 0, 5 => 0xfdce72
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 42 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 42 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 42 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 42 then wireAt i else 0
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
  | 4 => 13
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf814e60ee0a8eabec5cb340ab04f8172a6d57b199f92e9e5890eec4b656aba4d5e26d8184b3af45d4a9a5e2a36d5de040b871ebc
  | 5, 0 => 0xa81ab3c35fbb00713511aa232a9cc669
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_49 roots_49 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_49 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_57 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_57 goalM u ys) : RunD dom_57 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_57 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 16 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 0 = true)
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
private theorem z4_48 : ∀ i, 48 ≤ i → i < 50 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 50 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 20 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 20 → Z 5 i = true := (range_split z5_0 z5_16)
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
  scr dom_57 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_57 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_57 roots_57 goal_57 7 := by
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

theorem low_57 : Lower dom_57 roots_57 goal_57 7 := S_57.noCircuit

namespace S_58
def pairsG : List (Nat × Nat) := [(2, 0), (10, 8), (40, 8), (18, 16), (26, 24), (34, 32), (40, 32), (40, 56), (50, 48), (58, 56)]
def r1sG : List Nat := [2, 10, 40, 18, 26, 34, 40, 40, 50, 58]
def r2sG : List Nat := [0, 8, 8, 16, 24, 32, 32, 56, 48, 56]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [64021755592704]
def xsM : List Nat := roots_58.map (· &&& dom_58)
def goalM : Nat := goal_58 &&& dom_58
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x696907b1
  | 4, 0 => 0xd2fd553f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x505050500000000a000a000a000a0141400001414000280028000000000404040404040404
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x8984
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 59 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3e4b5b18b133b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3e0a5b98a0000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_58 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_58 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_58 == dom_58) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_58 goalM u ys) : RunD dom_58 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_58 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_58 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_58 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_58 roots_58 goal_58 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_58 goal_58 := by
    have h0 : isConstB dom_58 goal_58 = false := by decide +kernel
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

end S_58

theorem low_58 : Lower dom_58 roots_58 goal_58 5 := S_58.noCircuit

namespace S_60
def pairsG : List (Nat × Nat) := [(4, 0), (12, 8), (40, 8), (20, 16), (28, 24), (28, 60), (36, 32), (40, 32), (40, 56), (44, 60), (52, 48), (52, 60)]
def r1sG : List Nat := [4, 12, 40, 20, 28, 28, 36, 40, 40, 44, 52, 52]
def r2sG : List Nat := [0, 8, 8, 16, 24, 60, 32, 32, 56, 60, 48, 60]
def mpG : Nat := 0xfff
def pool6G : List Nat := [30907054424064]
def xsM : List Nat := roots_60.map (· &&& dom_60)
def goalM : Nat := goal_60 &&& dom_60
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb62537f2
  | 4, 0 => 0x729331ec
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x11111111000000008800880088008804444000044440002200220000000001010101010101010
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x8984
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 61 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_60 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_60 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_60 == dom_60) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_60 goalM u ys) : RunD dom_60 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_60 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_60 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_60 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_60 roots_60 goal_60 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_60 goal_60 := by
    have h0 : isConstB dom_60 goal_60 = false := by decide +kernel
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

end S_60

theorem low_60 : Lower dom_60 roots_60 goal_60 5 := S_60.noCircuit

namespace S_55
def pairsG : List (Nat × Nat) := [(1, 0), (2, 0), (4, 0), (1, 17), (5, 21), (7, 23), (18, 16), (20, 16), (19, 17), (49, 17), (19, 23), (20, 21), (22, 23), (33, 32), (34, 32), (36, 32), (37, 53), (39, 55), (49, 48), (50, 48), (52, 48), (49, 53), (51, 55), (52, 53), (54, 55)]
def r1sG : List Nat := [1, 2, 4, 1, 5, 7, 18, 20, 19, 49, 19, 20, 22, 33, 34, 36, 37, 39, 49, 50, 52, 49, 51, 52, 54]
def r2sG : List Nat := [0, 0, 0, 17, 21, 23, 16, 16, 17, 17, 23, 21, 23, 32, 32, 32, 53, 55, 48, 48, 48, 53, 55, 53, 55]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [43049111519232]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 3 => 2
  | 4 => 26
  | 5 => 183
  | 6 => 123
  | 7 => 15
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd6d7d1cb2cdc01c5
  | 4, 0 => 0xfe926a20fbbe5e61e9598f8ee6bc8e15e347ae9ce0930450db32c19ec2ccf77bbfcb1cf4b133f04ca88e3a26a54ee00197de310d92c7526c7be798fb6d6f6775668679cf55a481754183321e345e16ff3136f1982ea4013727decf1621c540f9108249d5097593bf
  | 5, 0 => 0x607bccb65ed623e75c1d1eab5a3711425933722a55d3af9054df1a4653d20a0351b693c45183ccfb4e41b44b4d4a86004ac315584aa7bd6e4882c8b047642cf34455646f433fe1f5411a7175410805933fe771643db878803b8f843d39a6794536a9057c368dfa69361dcf50356a32e533dede7b32fef10a32df36b6304074ec302641472d67c2f62cb161ce2ac522a32759199b26285dce25dff1a225bc273a23e43a2223e0024c210521d02058882d1fb5d19e1db84e8217cd35041635af2f14aae8071483df7711de724a11107d3810f49e470f34a5500f31ae2c0cabce3c0936eec308f96f7a0688120706286fec0583c49e019aa88b0067a87a005a6992
  | 5, 1 => 0xba1fc414b8b60586b6757892b601b6f0b58ee01fb52727eab44f5949b4191667b2589d71b1b24871b0d41b38b047c129b0261a32af0524d4adde49b5acd2e1b0ab2020c7a927ca70a90d96cba655bdbca61d2f80a598b752a31753b7a22b8d0ea02e09f299d0812b9713ce8c94fc755694e379cb946596109413112d93a4c8cc9308eed3902e0d20900f0bda8f68b6da8e35b6c98e1b83248d0c9a338c9c6f1a8aa6a3ab89565008835d2f7882ea58a7812882637fc925a97db3a2ea765cb827746f5573743bf721740e9ec570ec785370c717a870817c166e4bd4ce6b46d590694c7d2a693ad1dd684e794167d1f61766d8e28564a9e9a16364030c61350a28
  | 5, 2 => 0xfd536a39fcd45d86fad63ee9f96e662cf915e78ef8aa2cd8f75bdc30f4e43a9bf3e6fcb7f2c9b04ff20428e6f1c8532aeb146560eae7a9c5eade6856ea91b0f7ea680634ea623ca5e79f85e7e6ed5d2ce6e89c7ce6e007bce5ba5d1be37e929ce373bd03e327d97be30bbbcbde23d3e7d9c1d522d9a7a17dd98d2f96d647c573d632c204d591bce7d4cfbad6d37b66d7d24f2b31d1678c39d15adb5dd0193b91cff53c47cfe84ad8cca45c18c9d9e863c7001be0c5db20a5c4ba3de3c422f43fc281578abff72b5bbe1f7352bbda4250baf06e4dba9fa940ba906034
  | 6, 0 => 0x783eeb3e7824b799765cb82774afd8206f149ea96ebff4bb6ddf7d246da454756cf22bba6b56a6106b454bb36adaf0ae69788b9168c866b267e1c697655387395f12804e5df3cf145c379092575fa9eb56baafed52a92aa6528ef7014f1a1788446534ef4185c61340952ec23e10e69a3c7becc63c61b92138ecd9a837b716ff379ce35a342803e132d7b03e32cbe8e72f780f4e2b9d85e029f0a5d926f831bc2693b26c2485f879231ed2f31e286fb217fcb7531760dd5a157048001485fba713d1ffbe13c0a56113a671bc12c3ee3b12bc9db9128b312f11de724a1103754510ab7239105d2045103192430efe9232066ea6de05c2aad803b8717800d5415c
  | 6, 1 => 0xff1c5b1cf8c743faf6cbe636ee2da761edd6c4a5edd4f2cbece08e9decb5009beaa6bd03e968d19ae739d8b6e5da9ff9d647c573d49ae56cd44682d9d33b93bac9d9e863c8486080c5933e73c5725ffcc53e9485c1bbf05bbfb70f65be053fadb9c2216cb8d0b775b2b6305cb1095055aeadde77acfc0ebfaa804c55a9e908b0a96ded2ca655bdbca22b8d0ea2103d09a0dd3c669d685ced95686bbf9553dd50954c8cce927f06f491225c208ffb421a8fd40b788f3bbd518c5f2bff8c44f85a8603f16f85f29712828f11f67fc925a97fbddc4a7dc654b37dac210e7be4219c7a37419579ebcb4579d197a0
  | 7, 0 => 0xfc6186b5fab4a6aeede69525d51ee616bef1a836ba2cd26f9661eed3963660d1236d2b7b2352f7d61fde185d1249c6e80ed4e76f0893e084003c1023
  | 8, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00000000f0000f00f0000fcc00cc00cc00ccaa00aa00aa00aa5500ff005500fff000f000f000f0ee00ee00cc00eeaa000000aa0000
  | 0, 1 => 0xf500f500f500f5f000fa00f000fa0000ff000000ffff000000ff0000aa00aa00a000aaff00ff00fc00fcfe00fe00fe00feaa00aa000000aa
  | 0, 2 => 0xaa00aa00a800a8a500a500a500a511001100130013ee00cc00ec00ccff00ff000000fff0000000f000000a000a000a000afc00fc00fc00fc
  | 0, 3 => 0xaa005500aa00550000aa000000aa5500aa005500aaff005500ff0055aa00aa00a000a0ee00ee00ec00ec55005500550055cc00ee00cc00ee
  | 0, 4 => 0xf000ff00f000ff0000f0000000f0a000a000a000a0ff00ff0000000ffa00f000fa00f0cc00fc00cc00fcff00ff00f000f0fa00fa00fa00fa
  | 0, 5 => 0xff00aa00ff00aadc00dc00dc00dc000000000a000afa000000fa00000f000f000f000ff0005000f00050ff00f000ff00f0aa00ff00aa00ff
  | 0, 6 => 0xff000000f00000ff00ff00f500f5ff00ff0055000000005500000055ff00ff0005000500000000030003ff00ff00550055ff00ff00a000a0
  | 0, 7 => 0xff00ff00f000fffc00cc00fc00ccff005000ff0050ff000000fa0000ff00ff00a000000f0000000f000055000000550000ff000000550000
  | 0, 8 => 0xfa00aa00fa00aaa0000000a00000ff00ff00f00000ff00fa00ff00fafe000000fe0000ff00ff005500ffff00ff000000aaff000000fc0000
  | 0, 9 => 0xf0000000fec00ec00ec00ecff00ff00500050ff000500ff000550005000500050000000000f000f000000000f000005000500050005
  | 0, 10 => 0xaa00fa00aa00fa0500ff000500ffec00cc00ec00ccaa000000a00000ff00ff000000550000fa000000faff00ff000000f003000300030003
  | 0, 11 => 0xff00ff00ff00f0ff00a000ff00a0aa00a000aa00a0ff00ff00fa00faff00fc00ff00fc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x101066080803
  | 4, 0, 0 => 0xe08c034041458d4182411740e302964180821540450200404144004264090440e4001140e4078040e382804040420d4180828b414241004041440340e182844
  | 4, 0, 1 => 0xe08c0040e0829f40414d9e4046820d4046820040e0829d40e382834380829b41808d19418080844
  | 5, 0, 0 => 0xe082a83ca4c105323543a004140287124010050e082803ca1c6101e6543a70a113287201128d50e402004aa906020a1143a324142287048820d5427010532a1d0120a01438c2048ca87046020d5
  | 5, 0, 1 => 0x62082991aa4c105089958820a00cab0180829950e409041aa1c820040143af04141a87180971950e4090400a1c284567946020a116a87041419950eb028456a1c2805645439c5414228752482995
  | 5, 0, 2 => 0x18dc10532abc6020a6d50a004140293041421e5423080232a301053665498508ac6ab6180829950e3082708ad46020a11589c0414228704140345663010508a1c70508354610041192b11814cab5
  | 5, 0, 3 => 0x82082841aa3201004115f8c0414228718f811950ef410532a85e020a11498c200822873814cab560082841aaec105080158020a10028a184011950e3080474a1ce020ae546380414ca870a101ab5
  | 5, 0, 4 => 0xf1010500a28802083543c3200822c218082845144010400ac46100411439c5414cab7041420d5003011a0881d02c0a95410508206ab70414200542401041aa0828436355090041002820a10d805
  | 5, 0, 5 => 0xe3c10500a1d790040143a00a023287401402b50e3081956a1c80232355a8c0414cab1380829950e4010032b146020a6543823010f2871808c0450ef81041aa1ce020a1143be0410028704140195
  | 5, 0, 6 => 0x42bc10500a8460532ad50820a646a87041421e5143048208a84105006546020a124a87580828450e0828022a1c1050121498c0414ca8746142465840828406a1c62a0a65439c200822878e082805
  | 5, 0, 7 => 0x9a3010532a1c6101e114390580822871c1421e50e3070508a1c8045635498224142287209c20d50e402008ca1c80400ad43cc041422c5041420d50e3078596a84e020a1146020a6652c504142005
  | 5, 0, 8 => 0x421422b1ab4c6020a1143820a1292a10a1002b50e0828406ac46100465438c20108ad1041420d50e30119a0a1c905093d438c0538ca93181422b50e8010506a1c105067943900410f29304142005
  | 5, 0, 9 => 0x82082843ca1c14e08015b0c041422c1180828450e4010406ac460508ad58820a106abf041420d50e7010532ac4105080150820a10f2820a106ca50414200a8a4c802083550ac041422820a1004a5
  | 5, 0, 10 => 0xe302a590a1c28032ad43820a12b28c700828450e0aa8400a1c104a03561020a10028c041420850e7080232a1ce020a0143a00a946a87041005050e802804aa1c14e083546100410ba8718412995
  | 5, 0, 11 => 0x1ce0508ad43820a64f2870416b8d50ebc28056a84105080d43ac0414ca870a6558d5
  | 6, 0, 0 => 0xe082845635838c401422b60e80105083583a7041420d60e082841a79838c04154046001d0020a0143820a100466001c610046543820a1002b60e801050801838c200821960e30105332d838c46082846001c63e0411438c40082806
  | 6, 0, 1 => 0x1c802083540072008200501146020a1143820a10003642bc6020a1180211808299542301050865838c0a115ba60e308020835838c041421160e308020801838c041424860e323820a11838c1e0828460ea46020a6583af18401046
  | 6, 0, 2 => 0xe301120a6583d81840104600c46020a11400c041424a50ebc6020a658021181422b5008410508354021041420050e301054a65908c041420d6004c6020a11508c041420060ea460508ad83a9041420d60ea410508018007184022b5
  | 6, 0, 3 => 0xe3028432ad83820a10c8d6001c105006543820a1001960e3010508e5839c180828460e307820a65800718082505001c6200a9543820a1128d60e31005089583af18082806001c6029c11438c0414c8d60e082840095838c04140196
  | 6, 0, 4 => 0xe082a80835838c0a1158d6001c6100895438c0a1002b60e0828400358382241420d60e310120a11838224142006001ce020a1143a3041420060ebc60508ad83af041420d6001d7820a0143af04142006001c60532ad40070414c8d5
  | 6, 0, 5 => 0x6230105086583a91848284626301050835838c20801046001c6102411438c041423a6001c10508794007580828450e30284564580070a1158d5001c28400ad438c124010460e313820a11838c041421e60e816020a11838c58082846
  | 6, 0, 6 => 0xe3010509698007380829950e7010508658030180828450ea46100411800704142035b2846020a11838c0414cb9642310020a11839c180829960e30105093d800752482845004c1050835438c041423460e30105080d803118082995
  | 6, 0, 7 => 0x3820a106a660f106020a11800a1840104542a46020a11800c6e082845b8846020a11838c0414cab60e310020a6583db1808284600846100411400c041421b5
  | 7, 0, 0 => 0x7180829950e301050865838c0414225600846020a1143a918082846001c6100411438c041422b60e310020a118007181422b5001c10508354007041420050e301050835838c041420060e301120a1183af18082846
  | 8, 0, 0 => 0x718082845
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff100641e22e94aac4672739cdfc7fe4e62d2deeef6640700
  | 0, 1 => 0xcdec7b64ee2f407c07ffc1fc033911cfffffdbfffffe672239
  | 0, 2 => 0x33939802d01c921111b6e5762fff11fe406200c84e13dbddf6
  | 0, 3 => 0x32638300c80e73671f3fcdfc63391185bdddcb31b18d4b757b
  | 0, 4 => 0xc9fc5f80e00d0060061ffe20bfbcfda52f55dbfff569f7bfbd
  | 0, 5 => 0xff9ffcf6b7798000a13f41f803633a5e426213ff3fe867e73f
  | 0, 6 => 0xfe0d407ffebdbfff58000c006fff1210000027fff58dffe230
  | 0, 7 => 0xfffd5ff69778bf93f89fc1f80fff1001b01d03303181fc1ac0
  | 0, 8 => 0xfb9fdc8000003fff501ffbffdfe0fe07ffebffffc473fc1fc0
  | 0, 9 => 0x3005d2d55cbfff509fc5fc2c84c42000152c000a80084042
  | 0, 10 => 0x33d39e82f81fe94aac4640200fff10300e80f7ffc468242209
  | 0, 11 => 0x1fffff4ff8ff819c1cc3ffff7bffdff6
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff00078ff0de842841e31f380e7063f8c70c3c62841e31f38
  | 0, 1 => 0xfffe7bf8c70c001c00fff1ff8f18e187fff0c3c63e71e30000
  | 0, 2 => 0xf18e187fff3dc39c79fe31c30fff003f8c70c0000611e31c30
  | 0, 3 => 0xf1ff9f8000000380181fffffff18e1878c70c039c18f421420
  | 0, 4 => 0xf1fe1b8000003c63861ffe007f18f9c5085083fff861e31f38
  | 0, 5 => 0xff8ffc5085080000611e31f380e71e7f8c70c3fe3ff1e3ff3f
  | 0, 6 => 0xff8e187fff3dfffc18000e007fff0638000f3fffc18ffffc30
  | 0, 7 => 0xfffe1bf8c70c3fe3ff1ff1f38fffe180700f20380181ff00c0
  | 0, 8 => 0xf18f9c78c70c3fff861ff1ff8f18f9c7ff831fffc001ff1c30
  | 0, 9 => 0x7003f8c70c3ffc001ffffff0000000000f3c0007901ce0c7
  | 0, 10 => 0xf18f9c073831fc63861e31c30fff0038000003ffc0001ce3cf
  | 0, 11 => 0x1fffff8ff8ffc78c7ce3fffe71ff1ff8
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 93 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 93 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 93 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 93 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 9 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 4
  | 5 => 303
  | 6 => 260
  | 7 => 22
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfecc58ace6d6c1ba7cd8fa690d903aac
  | 5, 0 => 0x36ddd20335897bd934c8590232f470a33272ca6b325896c63087d0602f759c912ee3b74d2bbe23b32b66a2db2b3208982aee4bc92aa5800429b4d323294c3ae0282ad8bf26b3816d25640ed3249a25da2400a81123deffec236d2b7b2352f7d622b257691fde1f051fde185d1f3d77f01e65c3d21dfe64621de430bd1d8c99f21b825f801a6f51441a6939db1895bfef17eeb6de17b9423b179602481784a9ad16f1adc21613da6815bdd65d14d7794f1205513211442e5b1110d85410d1578a0ddb20840d19fdad0c8ccfdc0bcbad050bc98e2a0b6725a5099a45390917f06308a2a9580856cd8c06714148045e3732035b1de90220b029019e40ac01956e55
  | 5, 1 => 0x720567327200ff4a6ea6e2176c2436a86ba9956f6b6109356798c319674ff75466fd031f66f3162a6610730c65e97d1964c41d46630043e662f87d12622b6eff603318a86018e503600c3f425ff20b9d5eb936435d608ab65ca4058a5c7d2c245c3790925adcd6fc5986581b59803565581ce07657da4b2453eba1d85339791d52e96c2c51d0c7694fbfd8f44f4f47984edc878a4ccd42af4cabd8b84baf03664af737b14a6f4abf4a123efd48cf6ace47fe1e6f47219bc246bcb5ef439211b342b33f5741f758e9419c20c2418c2a68417c08954136361240952ec2402a69053ff6164f3fc579433fa334e33de6f6463d1266323bf49f2039009a7c385d6bff
  | 5, 2 => 0xa5fe5cc8a5f077dea5e2e6eba596eb89a52d3158a457dc30a34be279a2a5879ea28b53f9a27b9865a26e0e1aa1d575529f3391b49f1674809e8743b49dfff3929dd8ab199d2accef9ce053a09c5059929c2e2ae59b55c7a898b48abc981ac08c97aa8808974d19569498d9ed93b38d4d92808d3c903056138f71cf5c8ea467df8e8a343a8c9d0b1f8c46f3438c2a344e8b1554c188f16a3588a5ee638872da71872489c9858d8c7b84dc612183afaa508142b608813c173e80f75d1480ece1ac7fc4b9687eff06bd7ee4d3187d8e05c07d3221377ce021757ccce2e97b99e2d87b6ff39f765aec5e7640b8b975830ab4750fb80c74562ac672d7e7ae72cbd940
  | 5, 3 => 0xd93a32a3d92507dbd8a73efbd8a1bf30d892c514d7e09c59d790ac91d7765943d51ee616d4e9ee7bd466fc30d400fae9d053ab49ceed23dbccd98c28cc38d61ecc1ea279cbdf6aabcbdad118c99c5865c92a959fc8a9c300c7e72408c607cd23c56e2f5ac4ca4addc30f3d61c2e9cce3c2ca9c40c240aa13c1f96daec03d2479bfc5deffbe77bc7cbe58be1cbe3e8a77be053fadbd9f593fbc8f12d6bbd537dbbac9aafebaaa1cedba2cd26fba12ffb4b98c3202b971fe5db65ba5d7b5fd1ee4b3529809b3386464b2b6305cb1c6347cb061f4ceb02135c6afe2db56afc384ebac6dfbddac44c238ab68f934aa43683ca9d604a7a73ec886a72a14efa6a4295f
  | 5, 4 => 0xfdb93c9ffcc691b4fc6186b5fbc0e648fba6b2a3fb83c43afa2a2df0f9bfeadaf831d32af825bfadf6f2bf9cf6d6b13ef6cbe636f3cafd49f0561dd0ef796f78ef4b340beef30e90eec746bdedd6c4a5eb78b91feb4da694eb2e9905eb1779b7eab79648e9ffbedbe91e897be9051274e8eadecfe8906e5de793b512e739d8b6e702d021e6fc48b8e6d2923be6881c77e59b5ebbe5812b16e4da3be4e4c0083fe48747afe20c4b9de14b28c6e076c306de0740c0dc103327db5b00eb
  | 6, 0 => 0x39f23b443993e2b937f33d3e37cfdfaf37b848e4379e153f362910ed35c85379342935c63352dbce32abd2bd3272ca6b2f7892332b02e9f02afc17e62aa13bac2a28e49a29e018d5288066f32866334e284bd6bb251b430e24f153d524cfb63c2182bb76216887d1208c74591fa0885f1df3a8581d2294501cddcc081c4a31131b71fea31b58d5fa183709d6180b7bd4176ca1a0175d02601617511113e822e71379cf5c1249c6e8111a234f10aca41e10710c500ffabc5e0e9757710e50dca60da71bfc0ba0f6eb0a5e13fe09b478de099a4539062565c0054f4b9b024a52df023080a90211824901e5f4470174c22d01505f720124d1700109361c00804d26
  | 6, 1 => 0x7c1aba467a847ae579c3580e78d1490b765aec5e74e14ff774c71c52744373fa73a322927382512371523cd96fbbb0286edab9be6ec086196e98fec86beba3996b7acde46b70d9b56b4ba6a06b2a80c26a05bd7868111a2b674ff75466696b1166643a24663d229665a3174d64ee17b563cc237f63a4733160db804460769a71602887c159a155e65996289b58d505c4586ede0e57227ddb568436f9566a03545595da53531f131452f523db4f577b814f3d47dc4eae918e4dd5ab314bc868634b1693d64ae1062c49a9e39047cf14f8479e5ac5477f15a44479a7e740ce798c40c6c3393fc1c9e33f1df3553f020b743d22f5d73d08c2323c2019e53c01ed72
  | 6, 2 => 0xaff00714ac3a71beaaabda57a6dc21d3a6bd2373a6a2efcea5e2e6eba5678dc3a542467ea538f599a52812d9a3e41fb8a3c9ec13a32e1055a1b33360a1394aaca0741fd2a0550c9a9d5d81a09b752a4b9b499c499adf2fac998ea47b997e9dea990c6155970843d39661eed3965315f29588a9d79553c75a941ee1eb928aab7390aa027290217cb18f1cbef18f028b4c8e5b9c1a8e4168758dfb50e08b8dabd38acc88fc8a68fb878a3b609887e8588e869f6fdc863cd907861e25148289d7c082112b2681ac4a31811e803b8118f01380acfaac8092c7077fb17ead7e36a1b87df95a5e7d3837877d1de78e7cd87af27cb261947ca93c367c89c1b17c7dae34
  | 6, 3 => 0xfab4a6aefa7716b0f8d0a7cef891144bf51c34d2f2f9d09deedb2de7eed4b072eda90527ec090fb3ebabc705eb919360eb523041e94fafb6e81cb3e7e6835d86e575ff56e55b1352e540dfade2ec55e1e2a8d418e281fab2e25e28a0e1cc0034e114841ce0fbf411e0ba0062dfe6ef12dd1e0fa6db8af949da8e5b27d887ca38d46cce68d42de288d3461684d3347611d32be2dfd182bf82cfb70366cf4fe8d5ce77efd8ca21c25cca141635c59dedfec5095a34c4dc379ec4a0223fc404e3aec224e873c1ead472c1d0a0cdc1975700c1896d32be98f3a0be5bc154be4f6e8cbc67f6b4bc5f6c20bc45387bb8d05902b4e885dbb49f791cb17c39cbb024425f
  | 6, 4 => 0xffc7e226ff936efeff793b59fc045be0
  | 7, 0 => 0xf7570b67f150752ed8f9f269d1cd36f1bf98b147ba2e0454aaf62263a5e2e6eba3f876e68c2a344e82092a6e6e21827567d0cec255bbd1f444608fe23ed527902932dee327b801ee2659db2811927a6110d1578a0322b61c
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x6881440ad10088150a05100a140e2014880440a853008061062902b44852012090040a812008050a641008400a2050801c402852008052020902b40812010301440a0a03880582601008080a2010001c202800188140000002b000a2010910a40200000005a201100800000048010a40200000008000000180000000
  | 1 => 0x60804402c930080502401028080a205409804028500880500011028000610582990402c90088050a409008080e2016280c40ac50288140001080904402058018a40a512008040403102b148020542982402d0028805a242102b444020560004402c50088142440102848c020100014202852108159264100a14c9201
  | 2 => 0xc11010008020a0021441400648808000a1050010020a002104140042880800c01010010220a001044140001082800811010018a20a0032040580071008008010108014403012148050205100a040e2010881c402913008058205100b040e2010918a40a810088059205100b240e201
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x608080
  | 5, 0 => 0x366811904101182e10b15284c906224078e1a3058a12203860208284
  | 5, 1 => 0x895204463822310551064284f81261501f201078f1c2c5083c74e04
  | 5, 2 => 0x5e1172d581822420895860c10eaa026c4a11a14fa950a0304049d304
  | 5, 3 => 0x606db810409b310c1028b0421a8d18d19b202053ac3cc4c820ac0396
  | 5, 4 => 0x804df867c302101cdcd880811eaf34b5e170a55dba72e0792700420a
  | 5, 5 => 0x423c4b3840429d38283040c694810c28081081021b0298f3b7455241
  | 5, 6 => 0x4119b23e1028658ec4863a7081a8b10f09089070d107ca018644fbd
  | 5, 7 => 0x4101300e5a53b868d70404956c990080a50cecf068e8a1868c19382
  | 5, 8 => 0xee42169c6d7383c15b84113423d981178d02b5e0c692dca7046411b
  | 5, 9 => 0x34bbc18d0112349ddba633c78a
  | 6, 0 => 0x3591d0ab628d7a960331122eb89ad5422317529cc08e29514742784
  | 6, 1 => 0x475c484462c486a958223a2269dab365c58a356bd571627d7ae10204
  | 6, 2 => 0xb8c6dcc9e19c589f56bb8b0198d70552d51701014fb33c3507162bd5
  | 6, 3 => 0xab5ea06708c5d6a33aa4c71605d30c12bdcab45884a2198890d62723
  | 6, 4 => 0xa971c58462dc57a9398841224204b81295b462e8b1b02ea510c8d8d0
  | 6, 5 => 0x8c425b71604a347645b8b15ea55ab5e7b8a544086a011c5508c4586
  | 6, 6 => 0xa9311cf1612a31ab45c0409528daaee2c09ad66bb1468c5d40c08257
  | 6, 7 => 0xa34448ba96e74fb62dc5802e2bdca88c586633ec54b0c5884a33a7b1
  | 6, 8 => 0xa28c5d4
  | 7, 0 => 0x309122448612244860c2430612184861224306
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_21 roots_21 4 s ws hint
  | 1 => checkCutEntry dom_23 roots_23 7 s ws hint
  | 2 => checkCutEntry dom_19 roots_19 4 s ws hint
  | 3 => checkCutEntry dom_49 roots_49 4 s ws hint
  | 4 => checkCutEntry dom_51 roots_51 5 s ws hint
  | 5 => checkCutEntry dom_53 roots_53 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_21 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_19 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_49 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5_176 : ∀ i, 176 ≤ i → i < 183 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 176 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 183 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split z5_144 (range_split z5_160 z5_176))))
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
private theorem z6_112 : ∀ i, 112 ≤ i → i < 123 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 112 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 123 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 15 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 0 = true)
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

theorem low_59 : Lower dom_59 roots_59 goal_59 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c0c0c0c0c0c0c, 0, 2)] (by decide +kernel) (by decide +kernel) low_57

namespace S_61
def pairsG : List (Nat × Nat) := [(1, 0), (4, 0), (1, 17), (5, 21), (9, 8), (12, 8), (40, 8), (9, 25), (13, 29), (20, 16), (49, 17), (20, 21), (28, 24), (57, 25), (28, 29), (28, 60), (33, 32), (36, 32), (40, 32), (37, 53), (40, 56), (44, 60), (45, 61), (49, 48), (52, 48), (49, 53), (52, 53), (52, 60), (57, 56), (57, 61)]
def r1sG : List Nat := [1, 4, 1, 5, 9, 12, 40, 9, 13, 20, 49, 20, 28, 57, 28, 28, 33, 36, 40, 37, 40, 44, 45, 49, 52, 49, 52, 52, 57, 57]
def r2sG : List Nat := [0, 0, 17, 21, 8, 8, 8, 25, 29, 16, 17, 21, 24, 25, 29, 60, 32, 32, 32, 53, 56, 60, 61, 48, 48, 53, 53, 60, 56, 61]
def mpG : Nat := 0x3fffffff
def pool6G : List Nat := [49672051752960]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 4 => 16
  | 5 => 78
  | 6 => 75
  | 7 => 13
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfcc363a6fb70ffccf42c6f33e98767a4de40b583bc509fa2acfc08d79ccb2e7e98e52c0488f79a868764152a78527cee3f099a841fb2afee19689e831640f36f
  | 5, 0 => 0xdc421de3db4da194d86beb13d7a5745dd6b4d69bd3eb7302d3af844ccd167fabc855b79fc5921f83c3b8cd05bbfaae96b9267c18ae6f4338ab7def33a6739c84a12740949e42276b971f05b991bbe3fa8728da6486ee2b6080145ab97e3dfbab7d5789437c469bcb7bc0773478fb772d75a0ffd974d87a667430f06f7018cce76c9db6aa6c56926d6b8b1c176b8001ee627579d061a93ba05d20e2f259abf2f858f7494a589898925061bd0950030c5145816c3d43216c4741df154d3ff9c1333d06ba2c2e70997d2cc0c18b2bb2ffd72b8b8054234b39ad1f053ce31d7e65fd1d40e6d4147a7c800c5c15410b72bceb0a105bd409d5acd00976fc1801b9a23c
  | 5, 1 => 0xfaae0d6df8c95ad7f2bc5fc9f21d98abeec1b847ee771e4beba82488e7403b8ee6e66088e593fcaee3e339b9e256e02cde9107b9ddab15f2
  | 6, 0 => 0xd5faf238cd133ccaccb48c12cc79dd0ecb14522fc1ca31ebbe0e6fe4b79a6cebb67a6c83b61bbbcbabd57362a9fd5440a57944f89ed5c82397d046988dd0a5e78b84ec7a8b7f2d768b4a3d768aeb8cbe856ec4e77d0dd7437c198fe07bdee0dc7aa3c0637430f06f7276daf26cb46a0c6b3e973e6a00ee966877815a67f9105864c593d55cc2323a59e07bb9595dcf5f5829674156955d3e56798f4f55fbfd824c65983e4c06e7864bcc38824a751f1f49ca484545a0ae9d44099ede43bf601d3e0a75e93d0b225c384811773537f8992d3836de2c9b71eb2c3cc1332c02122f29aa03b1283f5fd5256e45e71893965f0ff49f00092839c50763e3b60182928b
  | 6, 1 => 0xf71871dff6b9c127f67f1223f21735f1f0f73589f09884d1e7ad1545e702f0b4db20839ed8d4ca31d83b6a75
  | 7, 0 => 0xe3c1d732dda09adcc57e2f84c2a4578bb9bca21da323d1d6788d0285782e51cd77f3a2c96921a5eb433ec291390efd911944d73e
  | 8, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc88cc88000000011111111111111110000cccc0000cccf333332200000000cc880000cc8800030303030303030308888888888888888011001133333333
  | 0, 1 => 0xcccc0044cccc0047333000022220000cccc00000000cccf300330033003300cccc0000000000033223322332200000000cc880000cc8b322330000000000
  | 0, 2 => 0xcc00cc00cccccc000000000333333330044cccc0044cccf333000033220000cccccccc00000002222111122221111cccc0000cccc0002222222211111111
  | 0, 3 => 0xcccccc88cccccc8b3223322330033000000cccc4444cccc011001100110011cccc8888cccc888a222000022220000cc00cc00cc88cc8b322332233223322
  | 0, 4 => 0xcccc0000cccc4447333333333330000cc00cc00cccccccf3223300332233000000444400004447333333322222222cccccccc0000cccc000333300000000
  | 0, 5 => 0x444444440000000332233228888cccc8888cccc000222200002222c0c0c8c8c0c0c8cb3333333001100110000cccc0000888a222222200000000
  | 0, 6 => 0xcccf333333300002222cc00cc88cc00cc88011003300110033cccccccccc88cc8b300330033003333cc00cc00cc44cc47333333322220000
  | 0, 7 => 0xcccc0001111000011110000cccc8888cccc0001111111100000000000000008888888b030303032323232cccc88888888888b333332233330000
  | 0, 8 => 0x3333333333332222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe080954281c10142208300426301124223011041e1c10140e0c10641c1c10141a30101404040054162810140e080894100808540e083054080c101406080804
  | 5, 0, 0 => 0x423010140a003830405099f06080a8022201014300c1012ca4cf020215488706080a93180809d5221c10138a6c602345940110e0832113208096518083052ca4cc020c1548980418b2912e080965
  | 5, 0, 1 => 0x4c2cc0202a7c8870405498f0404e2980e080855266010112a6c887040549a504042a93221c106526901010aa452020259498202702a910404e165263011a46a10898040551110e080a9130080805
  | 5, 0, 2 => 0x1c1010a8601010a594998060832910e0808551c301012ca4c7180405498c56042aaa220809c544301280aa4c60202a5498706080aa21c30128500441010084d38c0405498e18080aa504042965
  | 5, 0, 3 => 0x26d41010aa452820c59530b1808329322080b4522603820cacc8870405499164080a9322c4101526452820cac058c040548a410080a91180942f55444c0202a44c0202b9498c04b562931e601015
  | 5, 0, 4 => 0x88c7404b2980e0c101526386020ca4dc8c046949912e080a930e080855704438202a4c88a040549980404aa932860101516301016ea9888704055b0c04042a93060809c5
  | 6, 0, 0 => 0x26f488c04058013220809c54c4c88c04198991180833c622301012ced9113180808564444602025991132260101626e488c040591131c301016604c88c04058013300c1015004c89e04054991300c10162644c0202718013363011a5
  | 6, 0, 1 => 0x264470c040580114a080965009858c04054991180968160044c070405498b18080856267c8980405899116601016266c60202158d9118080966266c8980405931116301016004c8a5040540132290101526446020c59899118080b76
  | 6, 0, 2 => 0x301010a59509322301016004cc02021540113008096522301012cfd899118080a3622301010a5989913008085626301010ab180131c301015264460202fd898c04b40856264460202bd802222301285264460202f9898c04042a06
  | 6, 0, 3 => 0x263010150159313180808564c446020259931322601016262c6020269899116301066664c8980405899b2230106626301010c15888c04043166804c88c04059111163010162644c070405909318080856444c88c04198000221c1014
  | 6, 0, 4 => 0x131808305500446020c59401322601065266c88c0469898c0404d0562230101345989911808305626446020cf98013221c101526301010a59899130080966
  | 7, 0, 0 => 0x132230106526446020269899118080966264460202a1931322301016264460202198013180808550044602025940132260101526446020215899116301016266c88c0405911322301016
  | 8, 0, 0 => 0x1322301015
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcbf49100d36da6201fc07ffffd2440ca03d000d6adb2acb249674d02dbbf
  | 0, 1 => 0xfe0bf80bf802400fe0096ff074f1f0fe0090032fdf44001f407f72f42440
  | 0, 2 => 0xc1d3efc0000dbbf35fc2ffff80f400fffc91032b62462fe03f8032c9fe22
  | 0, 3 => 0xfff7fff72fdf5f001ff6ffcd020a02ff27fe772802400c1d3c7f72fdf5fd
  | 0, 4 => 0xfe03f88bffffe40c1d3efff2f4f5f000d8018bfff25ddfffc97fc07f0040
  | 0, 5 => 0x36888000d1bdcbfc97fc049019d35af6efffff2e4201fc07772c92400
  | 0, 6 => 0x6fffff25ddc1f7c7f4d0b0a0fffffd7f7074f1ffc1d3efcbfff2440
  | 0, 7 => 0x36800d00da00ff27f800d36004000000674d6adbbfff249677ffdfe40
  | 0, 8 => 0x3fffffdd
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf9e200019b79273001c01cfff88000f9e3f632e68c9089921b6301877fff
  | 0, 1 => 0xfffffe3fff8ed8cffe201cf870f1f0ffe20003e78fd8c000001c3e788000
  | 0, 2 => 0xe1c3fff00007fff061c09cfff8fd8cfffe000264f6dffffe3fe326481273
  | 0, 3 => 0xffe3fff3e78f1f0001c49cc1870203ffe3fe326486d8ce1c3f7f3e78fdfc
  | 0, 4 => 0xffe3fffffffff8ce1c3ffffe78fdfc001c01cffffed8cfffe01cc0070000
  | 0, 5 => 0x49cc0007dfc993db7fc0000000b9a32423fff8203001c00026480000
  | 0, 6 => 0x1cffff8000e1c3c7c01870203fffff7f3870f1f3e1c3cfcffffed8c
  | 0, 7 => 0x1fe319b09200ffe3fe319b780000001b632e68ed8cffe3b633ff8ff8c
  | 0, 8 => 0x3fffff8c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 30 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 30 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 65 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 65 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 65 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 65 then wireAt i else 0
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
  | 4 => 13
  | 5 => 121
  | 6 => 193
  | 7 => 20
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf3a05bd4da3eb329cc52f36dac6ff578aa3e6f31a9b25bd2a12740948dd0a5e78a5b713c75a0ffd92a1cd09a21e7b9b21f269c8f
  | 5, 0 => 0x9692f25a91b96ff9904150e38f6249848ec0617f8e800e5a8e61b0c78e492e4f8df3fafb8dd0a5e785da19217f81ee867cbe29877be357a67902dd8e788d0285782e51cd77f3a2c9776682217517cdda74b91d22747e6e1e73388c677077155b6bd900a0653667d8618636ce612786165ee2bd105d2a24b85cc2323a591fdf9957395e0952fa22df4bbde09749ca484543661bd6404fbe053fe561fe35b56025317af41c2f7217c027bb457b275c94c32594ed48232cdc1a22ec88f521e882422053042115b64ad2156c641814bf25be1464aace143fcd7c0fbb749a0c2243d40bd8e00f0bd001e2098448750949997108eeecd108eae8b9063ad8eb025fb025
  | 5, 1 => 0xfcde5778f538c17ef4eff3a7f4bc1a41f2304c6af02a6378ee186d93ed9b71bbeb82f204eb3e959ae92dda0ce8004a91e640a233e3c1d732e1ecd950dee81923dd80ddd0db20839edac18e35d7dfd7b4d628c33cd5d73f5fd5d6ca2bd2b01556cd37041accbb0b7bcbe35754cbbe0fe5cae00375c7c9a440c42c1df7c3a00a98c2f0dd90c2cce36ec26e32b6bcceecdbbc60b320bc246790bb9691b6bb0a7e57b51b53eeaa29a917a96cd23ba92fd621a8d12569a4b159eea4869feda427ef35a326a208a0ed6f27a0d0022aa0b0dec49deb0cee9aee49be9a817a1d992a822b9731bf22
  | 6, 0 => 0x5a4c472b5636ac8654a275ab523d81b0516491bd4e47719d4e2f9c214d74c1dd4b29f2c9499f19ae494068f64905b9f248cb8ba94779459b473ecbde4637ada745325ae344460e5c4441741444265af943e2c35c43bc545e438ca306437d8b7f42e5c3df428713274149bbcb412fc6e540a3b3863b801f053acbc176399ca66b393df5b337bbfe1834d6177a335d151e33054d3b2e2278742dc3c7bc2d8918b82962e93a2329fa6321232dd11a404ce9195f74301886e88914d52ea81464aace145db8a3124c7d47121598db1034f2250fd6416d0ef334200cfc69740b8b0e6405cb228a05304ddc04c36f2003b5e5e9023e0b87018aaa500165ceae00c9958b
  | 6, 1 => 0xbe0ae1a1b750cc4db70e598cb6ac893fb6065436b5e10cc7b4d3ee5bb0ecc6deb0b46aecaf7648c1ae1a988cab5134f3aa120ff1a9550c6ba7305970a6e0c42ea6821376a6476472a5e25b97a4d17b18a323d1d6a05639b79ff788ff9dbc80f79ad404d6995ce72299574d219744333995d93b74928b07269132a113913005408e58c91a8d96d47a857113ac7f6599de7f346c797bdf91897b80e0d17b69c6d27a1ea62279bff56a79854666794d838577e32820761bee3675488a7c70235e056ed843656d628eb36c68815369393e0e6921a5eb674d25b66711cf2a653667d8648c8d7361c1332d5ee01e1c5d5700715d261f245cb0fdbf5c2c0a365b9ff6d7
  | 6, 2 => 0xff343c92fdf10938fd3c3506fbdcfa7dfb7e49c5fad67edcf908b37af68c5e80f62dadc8f5f2fec4f3ab496ff34c98b7f311e9b3f256cf10f2500e80f0bdfbf4f05dd5cdee3f4a8eed448ad2ed04c123ebdda1e5eaf3f0adeaadceb4e72101e6e7146636e708ad03e6a9fc4be5b63f85e5537acfe4f948cde2065f60dff5a6efdff51e1cdf966d64df5bbe60de4e3a7fdb02d8fadae6b231daa42842d857ce59d7f91da1d7be6e9dd614e71ed5b63666d59c4180d561927cd3c6a572d210ff83d1191397d0da2292d0b6ed31cf0e756bcc003137c7d0788ec7a3dab2c7902569c771c7d6c72d62cfc5ba9f02c57e2f84c497efddc13e1e8cc0e48d2fbe2129a2
  | 6, 3 => 0xfffcab18
  | 7, 0 => 0xfcde5778e8865fd0e335c3d3e054aec2d3b21256cc9e836fc7ac3e4dc50133acc2be4c71b479dde1938a29818cff9f0a6888f6dc66c80b75653667d836487f0130ead9672f8f293226460bbe1acbddc7
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xc01030000000001003040a203003040e203000000e103001440e20100304c0203000080a203000080e203000280e20300324c8203003440a2030032080203000000210300000000000032402203003200220300420c1203000280e201001040a2010034041201001040e201000000000316340413010034080203d024041301d414480301003000a203d41040230100000c41000000000002d41040a301
  | 1 => 0xc910100000c1101000000e10100000411010000080101000000a101000000210100000c8103000008110300000c110300000c9103000000a10300304c0201000008010300304c820300324c820100304022030014480201002400e20300048412010034002203003240a203003240e203003200a2030020480203002404120100420c120100144c02010020480201000080a201000080e2010010402201
  | 2 => 0x8110100000c810100000c0101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 40 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x8021c3020a100030208080
  | 5, 0 => 0x2c64d9a162c7190244c172a580950850991244480f1c2c68c1628109
  | 5, 1 => 0x4c0448b3044ba5487caa3220408d1a280a2428049f0278e9c1638d0b
  | 5, 2 => 0x5e2c1093445701305d681164960936acc1702a948150245a62405389
  | 5, 3 => 0x916048a53e045913e519b2424588b3e6980b28248a7
  | 6, 0 => 0x7afda3e24e9ebc22edc9172e99123645cb436e0f921279b9b6cd4db4
  | 6, 1 => 0x3e040926a2448972e9ebc12e0f127049a1136ddcbd686dc91800493a
  | 6, 2 => 0x3ee1a9174d0d9274f5e0968799422445c91744491e12e5cc137048bb
  | 6, 3 => 0x22061017845cb67a4893602c80ba7af1f3972d0d9e3cedcbe12e8d89
  | 6, 4 => 0x74f5e0168e0dba7af1d3d024491e7a45b8124d1e1f367893d3f048bd
  | 6, 5 => 0x68459343625fba7af1d3d7900f09227888168e48ba24d0db572d8089
  | 6, 6 => 0x1
  | 7, 0 => 0x1224f1e127849e3c24f091278f1e1224f1e
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_60 roots_60 5 s ws hint
  | 1 => checkCutEntry dom_57 roots_57 7 s ws hint
  | 2 => checkCutEntry dom_21 roots_21 4 s ws hint
  | 3 => checkCutEntry dom_53 roots_53 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_21 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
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
private theorem z5_64 : ∀ i, 64 ≤ i → i < 78 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 64 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 78 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64)))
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 75 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 75 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 13 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 0 = true)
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
def pairsG : List (Nat × Nat) := [(2, 0), (4, 0), (10, 8), (12, 8), (40, 8), (18, 16), (20, 16), (26, 24), (28, 24), (28, 60), (30, 62), (34, 32), (36, 32), (40, 32), (40, 56), (44, 60), (46, 62), (50, 48), (52, 48), (52, 60), (54, 62), (58, 56), (58, 62)]
def r1sG : List Nat := [2, 4, 10, 12, 40, 18, 20, 26, 28, 28, 30, 34, 36, 40, 40, 44, 46, 50, 52, 52, 54, 58, 58]
def r2sG : List Nat := [0, 0, 8, 8, 8, 16, 16, 24, 24, 60, 62, 32, 32, 32, 56, 60, 62, 48, 48, 60, 62, 56, 62]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [33114701168640]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 4 => 40
  | 5 => 67
  | 6 => 20
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf850b8d6f7c10438ed3379f2ecaa495ed8908471d8319c41d58193acd4c1b94dce0b1677b96820f6b554b847b37bc5cdab63530ca8cbc9d4a6a5d3d7a0b357139d255a5c950ce79b7d66cc5373dab6e66a9d7491666e56b55fed78985ce91e58598127d85447092050a3b7174745f33a33222cf731a9a956317eab3e2c516be02c499060268ca81c1bd0e3511ba83a2d16e967b30ed0f4f20caf342f0300b4cf
  | 5, 0 => 0xf1b6fdf6ed3379f2e22a04a8ce0b1677c6330426c018f42bbfea941cb47284b3b26930b2abab4b52a90d58d0915cd8778ce244d389c5d80c85d3f3cd82ad632f7f15dc137ca2fc287c4ebb70761d2a19736f6c9b72bf2f366fec06cc6b6d2e20666e56b562865e7d5fc6bea85dbd6aa75520dbb952c5a8c2510f466e4bb708f84baf2d784a70dfc0482ccf6f420539b53fcd1a463eca70483b0dd7453b0cb787376d759b37411e2e364f04cb3460b32e3328742d320c5da431c95a622e36920a2c14d1472b10016c28e1c410226651e71f7a74781dd343ee1be7abae1a3d9d9117b655ee16e967b315384fb311100f440ed0f4f20c0fe6760340b9c001ad06c9
  | 5, 1 => 0xfad33afcf7973959f4275665
  | 6, 0 => 0xed3379f2b0c2758fa92b7524a21300479e7b792b9c08994092d509b385d3f3cd7d2307bf616ad6cd4a759e843ee011903460b32e2e36920a20b8053b1a3d9d911a38d8140c99170a02274ca801faf53b
  | 7, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa0000000000000155540000000000028282828282828280000555555555555aa00aa000000000111111111111111102828282828282828000555500005555
  | 0, 1 => 0xaa88aa888888888955540001414000000002aaa80000000550000005500000000aa00aaaaaaaaab5540000141400002aaa80002aaa80001111111111111111
  | 0, 2 => 0xaaaaaaaaaaaaab5555540000000002aa200002aa200005550555000000000a8a8a8a8a8a8a8a95555540155540002a802a80220022005555000055555555
  | 0, 3 => 0xaaaaaaaa000000015401540154015400080808080808080d550555050505050aaaa0000aa0000015554015555555556aa20000222200000000550000000000
  | 0, 4 => 0xaaaaaaaaaaaa00015541554155415542aaaaaaaa82828285555555544444444aaaaaaaa00aa00ab540154015555555402a802a802a802a8000000055555555
  | 0, 5 => 0x15555414155554142aaa802aaaaa802ad544554400000000aa88aa88aa88aa895555555554015402aaaa2222aaaa2220000000055005500
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x50c142425314b448714241422c04191142440314243c7142438314240c508d430508b4283142424320140c7142418314240c508440c20404
  | 4, 0, 1 => 0x24508b468508b464314240c7081418308140c714840c5098418314840c74c541834c540c5097458c142424204b40c5080424520b45431424
  | 4, 0, 2 => 0xc520041c508b424314240d31404683142424315d470714246c31424
  | 5, 0, 0 => 0x7de142114918314258c9785095f78204052434c509498850a0524f0c5095f2450a157de14801400c7142425e1422d5e3050a050060c5091f79314057c31c5095f78c0815
  | 5, 0, 1 => 0x7de1423549785220525478509490c50a152660c5094979316057c978805522431425946785096419e14257de1c5094978314252431c5095f0cc1425785080815f19e1425
  | 5, 0, 2 => 0x90c5212924314257d5785095f24308150090d3151f3050a1525e142a15f2431485003142011625e14257c90d31567243142525e081815f0c508057d0785095f39e1425
  | 5, 0, 3 => 0x7ed142854024314242431422d4024508b42450a1815f19e148525c0c5095f19e4c559c67850949b1e142526b0c5096a2431425783305094024308147de14201490c50805
  | 5, 0, 4 => 0x2e24314257c9785755f6de1425
  | 6, 0, 0 => 0x1f25e14857e925e142601f25e4c5501f78508059df25e14267c97850a167c919e14267c97931426009783142501f19e14257c9783142601f2450a157ee25e142601f25e142595f25e142691f25e1426
  | 6, 0, 1 => 0x2431424a9f25e142601f25e08157c97850806
  | 7, 0, 0 => 0x1f25e1425
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc00001f80000ecba501ffffc3c021cc32971345a81f81f
  | 0, 1 => 0xe7d96bf81d000fc086007803c3fdff01d03f03f00cf35a
  | 0, 2 => 0x3fffffff8043903d07df010ff3fdfff9fc30f24a7e07ef
  | 0, 3 => 0xfff021879e70030087df75afc0f01f87fbf9025001e010
  | 0, 4 => 0xffffe1f7df7bfffad7ffcb5fff0e7879ffcf0c318007ef
  | 0, 5 => 0x1fe5fabf0ff1f3e810e7df7bfffe73f87f280078c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf38c01ff1802cc3000039fff38c0144100133cff80381f
  | 0, 1 => 0xf38c01ff180001c0079c7800c73ffe71803fe3f02efbff
  | 0, 2 => 0xc73ffff1803ce3c079c600b30c01ff1f83ce3007fc7ff
  | 0, 3 => 0xfffc01e71e7133cfff9c600ff8f01ffffffce300000000
  | 0, 4 => 0xffffc1e71e73fff007ffe00fffcc7e71ffc31c318001ff
  | 0, 5 => 0x1ff1f83ffff1f9c600f38f39fffe73fe3f000019c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 23 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 23 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 47 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 47 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 47 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 47 then wireAt i else 0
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
  | 4 => 14
  | 5 => 23
  | 6 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xed2a41faceeacf47bfc1fb55aa9b7ff8a52d4dd9968e95f789c5d80c7f63d5ee7f15dc13736f6c9b4f2d79f43f76be11302b5c201001cab5
  | 5, 0 => 0xdf27986dde07dffad9bbfeb5d02eba3cca0542d2ca011d10c492eaf1c1a12072a92b75249ec973069e7b792b9a904f7692d509b36e93170c5edc5b294c93db9b2f6767cd2b20e3f0211d1ab80d4f12330c99170a0c8fdf1209f25aaf
  | 6, 0 => 0xfd6d7d12ef945754e96adfeab9f5ec8e4a8681082957f7c712ad2285
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x4c10100000000014c100c4101c4100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x8008048408
  | 5, 0 => 0x10aa2331b1247088d9
  | 6, 0 => 0xdc8dc
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_58 roots_58 5 s ws hint
  | 1 => checkCutEntry dom_60 roots_60 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_62 == dom_62) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_32 : ∀ i, 32 ≤ i → i < 40 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 40 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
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
private theorem z5_64 : ∀ i, 64 ≤ i → i < 67 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 64 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 67 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 20 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 20 → Z 6 i = true := (range_split z6_0 z6_16)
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
def pairsG : List (Nat × Nat) := [(1, 0), (2, 0), (4, 0), (1, 17), (5, 21), (7, 23), (9, 8), (10, 8), (12, 8), (40, 8), (9, 25), (13, 29), (15, 31), (18, 16), (20, 16), (19, 17), (49, 17), (19, 23), (20, 21), (22, 23), (26, 24), (28, 24), (27, 25), (57, 25), (27, 31), (28, 29), (28, 60), (30, 31), (30, 62), (33, 32), (34, 32), (36, 32), (40, 32), (37, 53), (39, 55), (40, 56), (44, 60), (45, 61), (46, 62), (47, 63), (49, 48), (50, 48), (52, 48), (49, 53), (51, 55), (52, 53), (52, 60), (54, 55), (54, 62), (57, 56), (58, 56), (57, 61), (58, 62), (59, 63)]
def r1sG : List Nat := [1, 2, 4, 1, 5, 7, 9, 10, 12, 40, 9, 13, 15, 18, 20, 19, 49, 19, 20, 22, 26, 28, 27, 57, 27, 28, 28, 30, 30, 33, 34, 36, 40, 37, 39, 40, 44, 45, 46, 47, 49, 50, 52, 49, 51, 52, 52, 54, 54, 57, 58, 57, 58, 59]
def r2sG : List Nat := [0, 0, 0, 17, 21, 23, 8, 8, 8, 8, 25, 29, 31, 16, 16, 17, 17, 23, 21, 23, 24, 24, 25, 25, 31, 29, 60, 31, 62, 32, 32, 32, 32, 53, 55, 56, 60, 61, 62, 63, 48, 48, 48, 53, 55, 53, 60, 55, 62, 56, 56, 61, 62, 63]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [51879698497536]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 28
  | 6 => 221
  | 7 => 297
  | 8 => 102
  | 9 => 13
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfe9ff985fe622c3df712df2de82b9625e2deb168e246cfe2dd319b1fdace6557d14277869b9c024c9a1a87688fa95d2d8c68a7577db08ace79c37ec274eb891870a75f3a6f1161ac6e971618694a315b574d14805493739a536fb9d2388318d726884579093ddd3a05c1bb8803ecde42
  | 6, 0 => 0x55fef53352e6be0452dd016252458a8a520bf1f5512202ac50d4f56750ab629e4ee6a7464b4877904a0de7e647bd5bb145e87e6b449994ea446cf9fa43dfafd841a05d97409b99ae405dcc663f73e4f73ea44c373e4d22ac3c51f1263b63da19390e7f5637a81082364aa9d83560ba8f33bf6f8232eafe2c2fcdec2f2e9d9b7f2e0930d72a27364e29b56a21290ad31b26ff6e5d24ff255724da51912442700b22cc046f202b10b11ea995cd1cca05801c3a23a11b747ab71b086a1c19fc57531877d4b617fe27651248a1151098cbe40eff1afe0e210ba20dc134f80cb431cf0bc6ee370b5678010a86407d0a3fef1409839f5f079807c70693b0dd03ecde42
  | 6, 1 => 0x9850ec649775a56595259cea9389f17c92326e2a91f3452691d722769051e8298f107a598e8f081c8e1bb8678c68a7578bf6a3398bdfb77b8b42c5158a50c9ed8a2d4bf185b2a1f2850ad5138459466c837a8c6f827dc35f801ada7a7fae25547da733507d1219947c686d067a1b27d479f025c378e3bdaa7776c7af76dc6ba276982ef6745170c374297a2b73c99dcc72cdbfff726415b6722bbfa871375cf96e3303ea6cd774b86be0d9c56b3f9cd46aa7ef636a307e0069a24dc1694fd5826883e5a266d5de4766ce27cc6653a89c65096c7464e3994361c0a984600ea66e5f22a24c5e7cabee5d39c2045c4150885abc58c35912af5457b0af5257a97b62
  | 6, 2 => 0xe2acd07be2327e14e1dc1dfde13a671adec89ad8dd97a275dba940b4d9e2dd62d922ad33d7fec837d716e291d635b37fd600e2d9d5a47930d5522739d4c9ad21d1a85ea7d0b3fe1ccf937540ce644780ce4cef78cd70b1c9ccfbc2b6ccd06390cc6bdd48ca7b16ddca6af4efca1c26acc8a63997c581faa7c51e1032c35954dac1cf5a0cc121f4acbef8e3c5be139075bcb629cbbc29a082bbcc3a82b99435fab9086504b6abd8d0b6396c22b5165039b474b0cab2a2ff63b0db4b96b092b641af2682bdadb569b6ab45d184a5d566b1a4b2004da067d746a050111fa00e49439e69a7589e2956589b87b07e9b4c2a139a51c30e9a14263599c77d6298b6bf8b
  | 6, 3 => 0xff4721fffe9ff985fdedc679fde247a2fdcfe576fc86b723fac053d1faa8ad91fa351dbff9393ff2f75d6ca8f71329eef6a699a1f5d15053f342f4abf2ac4715f24c59b8f070ebafefbb5575ef2a65e7ee70be08ee4e2838edbdfa38eb8d6cf8eb1c0bceea5d7f8ce8afa549e494ac88e336cdce
  | 7, 0 => 0x36c90eb035bd9f7035a1263435017f8434b3dda734a7e73e33bf6f82326c8bd831b6f59e2fed61602f840f8b2e1d68462d903f452d7eac952cbb319d2c621bba2788365426dbc0be26b56114257d5d362578e98623e95a462336074322a940eb22a507ec20cb0c8a2016bee31da4e0dd1bde7d8b1b086a1c1adb9ef91a23412a19af0e961999832f196c97d418fc4ac6181b6ec81682538b144ddb3d13ff4d941370e8061357233a1267e1be1194d57e118f15690fb172a50efb34120eeac9300e677d710d70cea20d1a20270c3233cc0c2d1daa0b84a54b097f425509313f1d0882600e075d40f705ab6a77043d33b9039ed434020165f701bcd516015f4010
  | 7, 1 => 0x69b46fdc693b83b4671277b566c18c79654c1463653bb5a9644ca87663b72ebb632d205c6226b0da607909e85d97f1e35d8ff6bf5bb9c0fe5b7c89cb5ab8a9c85a8e3dc25a06035559b7ce7359b6267957252236567c05d5560989cd55eaa36555ac70c554a15c7d5369589f52946c0d528cf084520bf1f551ccfdab512202ac50fabb2750f4e59f4f39f6e54f2d2da44f13fa594f0a25424dc551704dc28e604b8f344c4b5a261749ca78f44993a7f049099720488f51064887d501479792e145e87e6b447e87f5436f320742fbfe6c409b99ae3fdde7cb3fc6f07c3e82574c3d98ed6f3d3209773cbbf3fa3a76f99e391f6c3e380d240237ccf07c371bd762
  | 7, 2 => 0xa6df396ca6ddb1b8a5f61e06a5ee940ea375a935a18ed7a9a0b0d0eba006866a9fd634209f67cab99daa7bcd9b6f9ad19a43ff869a030f409937be1a97fa955c94fe731e94d8a18b94701f0694412ab393380fcc91afeed58fb464b68f6f7fe28e8f081c8ceba3478b55b5f88b29558b8a3184f08a0a54278898bcd587a221e285111d9f83dbb22d838cae8a8232e664814c09da8048c2d57fca39d47f821f9d7f3fea847bac4d1a7b248c767a451b0378accc34784cf58a780298a57711717b75f83f6675885984751d7b8573b46e60702d5a3d6fc2e2136f8e9e8c6eec8df16dc9e3346da0e0b56d72199c6c873f416c6caabb6c3bd3fd6aa7ef6369e273f2
  | 7, 3 => 0xdc53f17ddbc31d8bdb94eee6db5079e6dae3d806d971458ed7899138d61a4d78d5a576d8d57f7a4cd4c9ad21d430d163d42e0e53d3d2c29fd3787394d2b04a79d24d8852d10c1a82d0eb8f21cfd785f5cf9e09dacf7f2372ce644780ce0a5812cd10a458cc945c56cc51631ccc4e89a5cc4c6a16cc28ec1acaea07e8ca867fc3c928a34fc6c6010cc442d85bc019e591beab9042bdbc3f11bd68c1f4b9947db6b97267d8b8d80bcbb893cf1fb7acd4f3b7984b7bb765a26ab72d6d7cb46a87eeb320141eb1d2d40ab1a60c98b02ea413b00e18b2ac2c1e29ac2a5629ab4b75abaad28419a93f9e2aa9188f98a91087dfa8d17e70a85b9c23a84315e6a7132ca2
  | 7, 4 => 0xffbea528fef815ebfb88fb78fb155584f99c3aebf91c22e6f8a778f9f7c43d1bf66b780df4d2a7daf4b90c83f4a6bcb5f2d6ebbff1de31ecf12222e6f04df3e5efa703a7ef57b8faeedc5c93ee091011ee064d01ec4191a9eb54bd5de9231e99e7d106dae77177a8e75e6341e7079fc2e70699a9e6e489dbe6334511e62b425de61bbf4ee348efe9e2cbffe1e28aff25e24bb148e0addcd6e054a0c7de463863ddebd2b7
  | 8, 0 => 0x9479d44292e1305c91ffdd0790dec3a290c13cd38ed4acb68c27a78486ac8c4885a3bc0f84fccbd18128f3f37c3a52057ac297f576b73a4773a4843a71e901896d16df326afb3f026ad542766986998d6983d67d690b818464a0a81561b0ce8d603fd012595bb8d4592b668a58bcfd2351a2f1b54e2dd3f54b550f7144aae8624307780a41e4c4533e6650093c79d3023a2919be36fa74a834bd92e330452eee2d505d862c9d909e26c74c06259565192290b61e1f601c511d0c61251c1a73291ae5543519ce3c52180f157b16ed244d167506e1140ddc3212b53745107a54a00d2e3d660a4a180908692cc306d33f7404e466b6031fab5e02c7e1c601dd076b
  | 8, 1 => 0xfffdfc59ff0a3806fcc46471fabd7400f8437cc5eb5f51f7eb406b8feb0c2808e7ea3437e27df1c3e2182b15d7a6873cd6fa1347d6494dafd6363344d533aff5d2eeb599d2517d30d118e234cddc3d11c70cbdc8c5825014c4d9d7b5c2d474bfbd880469bab4727ab9a45e1db0316723ad7136f2a8fc3611a8aceb64a6ea9da8a0c6aa12a08ce91fa05bcc13a039bc459b0132a194ea2150
  | 9, 0 => 0xee12c54de5f2c308d43a869fc02871debc1d1430b03b1c5f8f8b65ae8061f0324dcf06ac3e51fe3b358f846f242a74e0167ebc1d
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ffff0000fcfcfcfcfcfcfcfcf0f5f0f5f0f5f0f5ffaaffaa00000000f0f0f0f0f0f0f0f0ccccccccccccccccaaaaaaaaaaaaaaaa0000ffaa0000ffaa
  | 0, 1 => 0xffaf0005ffaf00050050fffa0050fffaf0a0ffaaf0a0ffaaffffffff00000000ffaa0055ffaa00550000fffa0000fffaffffffaa00000000ffaa0000ffaa0000
  | 0, 2 => 0xf0f0fffff0f0ffff0000ffff0000ffffffaaffff00000000fffafffa00000000ffff0055ffff00550055ffaa0055ffaa0f0f0f0f0f0f0f0f0055ffff0055ffff
  | 0, 3 => 0xffff0055ffffffaaffaaffaaf0a000550055005500550055000000550000fffa0000fffa0000ffff0005ffff00050005ffff0005fffffffffffa00000000
  | 0, 4 => 0xff00ff00ff00ff000000ffff0000aaaa00000f0f00000f0ffffafffafffafffa00000000ffffffaaffffffaaffffffaaffff0000ffaa0000ffaaffaaffaaffaa
  | 0, 5 => 0xffaaffaaffaaffff0000005500000055ffff0000ffff0055ff00ff00ff0fff0fffffffff005500550000ffff5555ffffff00ff00ff55ff55ffaaffaa0000ffaa
  | 0, 6 => 0xf0f0f5f5f0f0f5f5ff00ff00ff55ff00ffffffff00550000fffffffff0f0f0f0fffaf0f0fffaf0f0ffaaffaaffaa0000ff00ff00ff00ff5500000000ffffffff
  | 0, 7 => 0xffff0000f0f0ffff0000ffff0505ff00ff00ff0fff00ffff0000ffff555500000000ffaaffaaff00ff00ff05ff05005500550055ffff00000000fffafffa
  | 0, 8 => 0xff05ff00ff05ff00aaffaaaaaaffaaaaffffffff0000fafaff00ff00ff00ff0f5555555555555555fafaffff00000000fffffffafffffffaffffffff0000ffff
  | 0, 9 => 0xffaaf0a0ffaaf0a00005000500050005ff00fffaff00fffaaaaaffffaaaaffff0000fafa0000fafaff00ff00ff00ffff0000ffff0505fffff0f0f0f0f5f5f5f5
  | 0, 10 => 0xffffffff00050005ffaaffffffaaffffaaaaaaffaaaaaaff0000ffff0000fafaaaaaaaaaafafaaaaffaaffaaf0a0f0a00000ffff0000ffaaccccfefeccccfefe
  | 0, 11 => 0xffff0000fffa0000ffff0000aaaa0000ffffffff05050000f0f0f0f0f0f0ffffaaaaaaaaa0a0aaaaffffffff00000055fffff0f0fffff0f00055005500550000
  | 0, 12 => 0xffffaaaaffffaaaa000000000f0f0000fffffffffffff0f0ffffffffffaaffaaffff0000fafa0000fafafafafafafafaffffffffaaaaaaaa000000000f0f0f0f
  | 0, 13 => 0x555555550000555500005555ffffffffffaa0000ffffffffffffaaaaffffffffffff0000000000000000fffffffff0f0aaaaa0a0ffffaaaafafaaaaa
  | 0, 14 => 0x5555fffffffffafafafaffffffffaaaaffffffffffffffffffaa0000000005050505fffffffffafa0000ffff0000f0f00000fffff0f0fafaf0f0
  | 0, 15 => 0x505000005050000fffffffffffffafafafafffffafafffffffffafafffffafa0505050505050505aaaaaaaaaaaafffffffffffffffafffafffffffff0f0ffff
  | 1, 0 => 0xffffffff00005555ffffffff00000f0faaaaafafaaaaafaf0000050500000505000000000055005500000000555500000000000000000f0ffafa0000fafa0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x13040302015090302011051503020100514030201105130406030150c03020112504020111005040201111050c0f03020150c0302010e50c07060d0150c0b0302015040302010a5090806030150704060501504030201005
  | 5, 0, 1 => 0x40302011051a040302015130402011150406030100504060301105040617011650c0806050150403020119518080302015070406170150c060d0116509080201115
  | 6, 0, 0 => 0xc072803020160c2706030126609070302011d60004080201115070403020125622090803020162414080302016072003020123622070406030160c210302011d60c200302011f60c071e030201607140302011d607040302011c6071b0403020160004030201005
  | 6, 0, 1 => 0xc0603011d1660c200603010060c080302012e60c2d2003020160c2c03020116600090803020150c200603011060c200617011662b130302011d607041703020160c030d02011660c2003020119600140803020152b0302011d1660c270302012a60c07290603016
  | 6, 0, 2 => 0xc080302010060c200302011060c1a2003020162b070201111d634270302012a607330403020162b080302011d620040603011660c132002011160c073206030162b072006030160c130603011d60c270302012660c0731030201620060301163060c072f0302016
  | 6, 0, 3 => 0x7040201111661320030201306040803020116607040302012e62b072003020160c130302011d60c0703020139620080603013060c080603011d6072706170130607200302013860c072006050160c200302010060c072706370160c0736030201635070302011d6
  | 6, 0, 4 => 0xc200302010a604170302011661b200302013060c3e2703020160c1b0302011d607040302011060c080503020160c240302011060c2803020116613200403020160c073d030201620040806030160c3c29030201620030201163b60c073a03020160c22030201106
  | 6, 0, 5 => 0x24040302011660c07440302016270243111630609072006030160c3c2706030161b2004030201627420302011660c4108030201622040302011660c21200603016070603011d30640270302013f60c080302011d607040302010060c220802011160004060301165
  | 6, 0, 6 => 0x40806030150c270201112a60c2703024c4b60c074a0201116220803020130607140803020160c270302014960c072706480160c0747030201607200201113b60c290302011660c070302461d620080302013b6452703020116607040603011d60704080201116
  | 6, 0, 7 => 0xc200302015162404080302016070302011d3b60c2703500116622070402011162706170116306241b04030201607044f030201622040803020160c3c2703020160c080302014e600130403020150c4d030201166240803020130609070803020160704050302016
  | 6, 0, 8 => 0x7560403020160c072003025560c2002011110633040803020160c270302015460c07290201116001b0403020152b132003020160c270201112660c072703025360c072706174360c520302011660c030201100060c3203020116641070403020162b20030201166
  | 6, 0, 9 => 0x2004020111166350720030201657072003020160c073202011162b072002011160c520803020160c130201111d62b200803020162b070603011d607040302014e620020111163060c072c03024360c0201111d1660c1320060301604030201160060c20020111006
  | 6, 0, 10 => 0x4027030201266200403020110607040603011660c132003020160302011d16306142003020116615200302011660c0703020158604080302011060c070605011d620030201003060c130803020160c0302011d0060c130302011c620030201103060c030201101d6
  | 6, 0, 11 => 0x20040802011160c270617431660c2703025b16613040302011d65a072003020160c072006170165904030201166040302011d1660c271702014b60c07030d02016200802011130609200302011662004030201006130302011d3060c080201111d62b070302011d6
  | 6, 0, 12 => 0x56040302011660c212002011161307040302016070201111d30607040806030160004020111165080302011d3060c074a0302436142008030201627060343163060c5e2903020165d072703020160c0727065c016141b2003020160c560302010060c22080603016
  | 6, 0, 13 => 0xc270603012a600040302011050c074a060301607040201111d65e27030201606590408030201604080302011d60c5f20030201609072002011160c3c2702011160c07200302466092008030201607200603013b6
  | 7, 0, 0 => 0xc2008030201107000c270617011660c27030201164b7000704080302016650c27030201167640c20030201167002703024316306610c632703020170c0727621702017000c240803020160727020111163070c0727480302017000c5e270603016072420040302017610c07290302017340c27030243167
  | 7, 0, 1 => 0xc074a03020166b0c200302011675907270302433070027060301163060c07270201116a72717030201163070c69072703020176107270302016070c68072703020176707270201113070007200302013b6400c270201111670c07200603011670c072703020166734615e2703020170c0727030243257
  | 7, 0, 2 => 0x22070403020160c3c270302016f70c07205203020170c07203203020173407270302016f70c072703024c6e70c13200302011d76d0c072003020170000070406030156c0c5e2703020170c07271703024370c59200302011670c200302011d167000c270302012a60c27024c0111167614027030201167
  | 7, 0, 3 => 0xc0727030201737000c07290302016720c07270302017400c072703024372703024c01163070c1307200302017000c270302012660c0720080603017000c20020111166000724040302016640c072002011170c07712703024372b0c070302011d70007270243113060c7007270302017640c20080302017
  | 7, 0, 4 => 0xc20030201006400c07270603017340c2003020116700345e270302016000c200302011060c07200201111d7750c270302011670c59200803020176b0c07200201117000c632703020160c20080302011d76b0c200803020170c5907271702017740c072003020170c56200302011670c5e270302012a7
  | 7, 0, 5 => 0xc0720030201257760c270302011676c0c072706030170c27621702011670c67270603011670c07050302011d70c072706034c0170c22072006030170020030201163064007270302016a7000c0302011d1660c07200302011c70c67072703024c70c071b2003020170c27030201166f7640c070302011d7
  | 7, 0, 6 => 0x610c3c2703020176b40072703020170c59070302011d707200302011d307002004030201166790c07200302017610c5e2702011170c07270243111676b0c070302011d7000c07520302016000c07320302016000c20080201116780c07270302017002b072003020160c0727030201777000c130302011d6
  | 7, 0, 7 => 0xc07270201116e7000c270603431665907200403020170c27170302431670720040302011d70c2207080302017340c200803020170c7c270302011670c63276203020170c0720170302017610c270603011670c270302017b1670c074a0302016a70c072703027a017590720030201307276203020116307
  | 7, 0, 8 => 0xc595e2703020170c07270302436076b0c072706034370c07270617011670c07712003020170727030243163070007200201113060c07275c0302017000c070201111d60c07240803020176b0c270201111670c07270201116f70020080302013066b0c074a0302017000c080302011d60c075e270603017
  | 7, 0, 9 => 0x403020116534400727030201707270302016e3070c07270302436a70c07270302012a70c07332003020170c5927170201167340c070302011d7072706030116307400c270302431670007200402011160c27030201163f7220907200302017072414200302017002004080302016400c07200302017
  | 7, 0, 10 => 0x59070403020160c20080302011670c2706034c011670c07200302012e70007040302011d60c07270603016a70c672703024c1670c07277d0302017000c3c270302016670727060301307592703020116307400c270603011676d0c20080302017000c5e270201116000c2120030201600070302011d306
  | 7, 0, 11 => 0xc07200302011072b07200302011d76b0c073203020170000040803020150c07632703020177c07270302013076b40270302011670c71270302011673461270302011670027020111163067e0c0727030201707270302017b307650c072703024370c0727030201267780c270302011670c0720020111167
  | 7, 0, 12 => 0xc07271702012570720030201163076c0c270302011670c22200302011670c070302011d1670c07200302010070c0727030201817000c200603011662b0c0720030201734075e270302017640c072006030170000070402011150c20170302011670c27800302011670c07270302017f7000727060343306
  | 7, 0, 13 => 0xc0727370302017000c072706170160c07200302016a7760c5e270302017072703020125307400c20030201167072004030201167340c632703020170c07200603011d70c07200802011170c24200302011670c5e270302016f70c07200302016070c13070302011d76b0c072006030170c07276203024c7
  | 7, 0, 14 => 0xc07204f03020170c22200803020170c07080302011d7072717030201307610c5e2706030170c0727060343167000c132003020160c07290302016f7640c212003020176107712703020170c070302011d1c70c5e270302011670c0720050302017000c20080603016400c07270201117344027030201167
  | 7, 0, 15 => 0x650c072003020170c41072003020170c59270302431670c07200302018370c07270302018270c24200803020176b0c270302431670c277d0302011676c0c072702011170c6727020111167002b070302011d60c0727024c011170c22072002011170c241b200302017614007270302017072008030201307
  | 7, 1, 0 => 0xc2703020116607000c070603011d6610c270302012a76b0c27060301167610c270201111670727800302013070c07270302850170c07270603016f70c07270603016e70c07270302018470c705e270302017000c1b2003020160c2703020116267000c072c0302016072004080302017760c63270302017
  | 7, 1, 1 => 0xc3c072703020170007200406030160c07240302011d70c2003020116007860c072703020170c07562003020170c075e270201117000c270243111666727030201163070c0721200302017072703024c013072207200302013070c22070302011d70007040302011660007200603013060c3320080302017
  | 7, 1, 2 => 0x610c27030201267000c220803020166b0c072702431170c276203024c167220720040302017750c072703020170c07200302014e7870c07270302017072420030201307
  | 8, 0, 0 => 0xc2702011116600610c07270603017656b0c07270302018000c07270302017b70c072703024c01168000727620302013076b0c590727030201800000720040302016400c072703020116800760c07270302017000c6707270603017000c59270302011670000072003020130600000c070302011d6006b0c27030201167000c07270302016f7
  | 8, 0, 1 => 0xc7c072762030201865340c07270302018000000070403020150c072762030201168000c07270302012576c610c0727030201800002703020116306760c0727620302018000c072003020116700340c27030201167006b0c072702011176c0c670727030201800000c0727060343600000c5e270302016000c7c07270302017650c5907270302018
  | 8, 0, 2 => 0xc590727030201168006c0c07270302017000c6727030201167000c072703024c017000c22072003020176b0c072703020116800000c07200603016000c072780030201700400c07270302017000c07712703020170034610727030201700000727020111306610c075e270302018000c0720080302017000c072717030201700590727030201307
  | 8, 0, 3 => 0xc27060301166340c0727030201168000c2717030201167006b0c072703024370c590727030201258000c6707270201117610c590727030201876340c07270302018000c075e27030201700000c27030243166000c072702011116700610c270302011670c5967072703020186b0c67072703020180c7c5907270302018000c0724200302017
  | 8, 0, 4 => 0x640c07200302017000007270302433066c6b0c0727030201800340c072703024370c6707270302016e8000c2703024c01167000c07270302016a700000c072702431160067072703020130700400c27030201167000c0727030201607340c6707270302018006b0c0727060301700610c0727020111700072703020116307000c5907270302437
  | 8, 0, 5 => 0xc072703024316700000c0720020111600000c20080302016610c07270302011686b0c07276203020180c7c6707270302018000c590720030201776610c07270302018000c2762030201167000c07200302011d7006b0c07200302017000007270603013060c670727030201168610c07270302016f800000c2003020116600650c07270302017
  | 8, 0, 6 => 0x6b0c07270302016a8000c07270302016e700340c07200302017000c07270603011670c07271703020116800610c5e270302017
  | 9, 0, 0 => 0x727030201306340c07270302017000c072702011160c59072703020176b0c07270302017000c270302011660c0727620302017000c07200302016000c07270603016000c07270302436610c072703020170c67072703020170c0727030201167
  | 10, 0, 0 => 0xc07270302016
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xfffc007fff80035f6f6df7ef9b6079bdb78b1e4dbe19ff208102000793da78b164d3592c4595ab0a2a86698870e71e4000ff20001ff9
  | 0, 1 => 0xf86c017fce80081e4ffa00c5ffd0003fcf8807fe7fffffe0810200f864037fce0018000ffa0001ffdfffffc82040803e19001ff38000
  | 0, 2 => 0x793fff8b17ffc000ffe0001ffff867ff82040803ffdffa0810200fffc037fff80181e6ff200c7ff9f86c25874e9b2c1e6ffe00c7fff
  | 0, 3 => 0x3ff8031ffffe19ff3ff39b30079803003180181e600000c6000fff4007fff0003fff005fffe002000bff8000fffffffffa0810200
  | 0, 4 => 0xf803e47fc07f00000ffe0001e7900002580001b2fffdffbfffdffd0000007dfbf7e7fffff3ffffff9fffc007fce0003e19ff3ff39ff9
  | 0, 5 => 0xf867fcffce7ffc00000c0000006fffc007fff801be00f91ff2bfcbffffff82358818000fffe3c7ffff803e47ff1ff1be19ff20811ff9
  | 0, 6 => 0x793ff78b16edbe00f91ffc7fc0ffffff82358803ffffffead5b34fff7da7fff64d3e19ff3ff38200f803e47fc07f18000001f7efdff
  | 0, 7 => 0x3ff80006cd3fff001fffe082f803e47fcaff03fff001fffe1860000007dca77e7e00f91ff03fc20798030031f7fc000001f7eddfd
  | 0, 8 => 0xf80be47fc0ff02bffa621cffc79ffffff82047df7e00f91ff01fcb57996778f18e1abfdffe0810200fffffefffffff7fffffe0811fff
  | 0, 9 => 0xf867d87fce64c00020040002002f803feffc07ff6a19ffe1c39fff0003da800075f7e00f91ff01fff0003ff8040fffc1e4f69e3c79b6
  | 0, 10 => 0xffffff8204880be19fffff39fffa8669b870e71fc000ffe0001f7da86698874ef1e7e19ff3ea11b300003ff80007fe7592f6f95abdff
  | 0, 11 => 0xfffc007fff0003fff0001c38000ffffff824488001e4f69e2c5dffa86698820471e7fffffe0810206ffffda7fffe4d01e600c00c6000
  | 0, 12 => 0xfffe98fffff1e4000000152a000ffffffffffecd3ffffffff39ff9fffc007fbf0002bfdf6bfefdd7dffffff870e79e4000000152a4cb
  | 0, 13 => 0x78f1861800059c0000386ffffffffce0803ffffffffffe79ffffffffff88000000000001dffffffda070e60c3fffa63fefdc79
  | 0, 14 => 0x61bfffffffefdf7dffffff870e7fffffffffffffff90000000040820bfffffffefc200fffc007ab50003ffff69fefd934
  | 0, 15 => 0x50080000408003fffffffffff7daff7ffffbf7fffffff6bffffd7d50082500408a0aa19a621c39dffffffffffff7ff7ffffffead5fff
  | 1, 0 => 0xffffff82040e1bfffffe08106cba866bd870e7bec000094000028200000000318018000001e3c60000000000000132ebfd001fefc000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffff87ffff0e39f8f61f0e1830e7ffdffc39e0dfff8fe14000000e7e3d87c3860c3190c4190a1020a2e2982f3e70e000000000003c0
  | 0, 1 => 0xfffffffffff0fc00000000003c0e7e3d87c386fc3ffffff4000000ffe3fffffe70fc00000000003c0fffff850000003ff8fe1fff9c38
  | 0, 2 => 0xe7e3dffc386fdc00001e00003c7ffe3ffd0000003ff8fe14000000fffffffffff0fc00700000063c0181c2783c79f3c00701e00063c7
  | 0, 3 => 0x780018f1fff8fe1fff9c38001c078001801c0070000006000ffe3f87ffe70e3ffffffffffc3f001c0780018f1fffffe14000000
  | 0, 4 => 0xfd03e07fc07f0000001e000000000000780000f1fff8fe1fff9ff80000002fffffe3ffffe1ffffff8fffff87ffe70e3ff8fe1fff9ff8
  | 0, 5 => 0xffe3f87ffe7ffc00001e0000007fffff87ffff0fff40f81ff1ffcfffffffd001801c00001e03063c7fd03e07fc1ff1fff8fe140003c0
  | 0, 6 => 0xe7e3dffc386fdff40f81ff07fc0ffffffd0018003fffffff0e1830ffe3f87ffe70e3ff8fe1fff9c38fd03e07fc07f1c000000bffffff
  | 0, 7 => 0x780000003ffffe1ffffffffd03e07fc7ff23ffffe1fffffff0000002ffe7fe3f40f81ff07fc7001c0780018f1c000000bff9ff8
  | 0, 8 => 0xfd1fe07fc1ff028bfa60bcffc38ffffffd0000003f40f81ff01fc75d1d67d0c18f1f9f8f7f4000000fffff87fffffe3ffffff40003c7
  | 0, 9 => 0xffe3f87ffe70e000701e0006007fd03e07fc07f028b8a7ebcf9fff00000000000003f40f81ff01fc700000780c18f1f9f8f61f3e7bf7
  | 0, 10 => 0xffffffd001801fff8ffffff9fffa2e29faf3e70fc00001e0000000a2e2982ffff0e3ff8fe1f0e183000000780000f03190c4190a1020
  | 0, 11 => 0xfffff87ffe70e3ffffe1fcf9c38ffffffd0c180039f8f61f0e1bf7a2e2982c3860c3ffffff4000007fffff87ffff0e000701e0006000
  | 0, 12 => 0xfffff87ffff0e00000000f1e408fffffffffff0e3fffffffff9ff8fffff87f3e70e39f8f61fcf9c38ffffffff3e70e00000000f1e7cf
  | 0, 13 => 0xc18f1c00001e00003c7fffffffffe70e3ffffffffffc38fffffffffff0e000000000003c7fffff87f3e70e3ffffe1fcf9c38
  | 0, 14 => 0xf1ffffffffcf9c38ffffffff3e7fffffffffffffff800000000c18f1ffffffffcf9c38fffff87c3860c3ffffe1fcf9c38
  | 0, 15 => 0x181c2000c18003ffffffffffc38e7e3dfff3e7fffffffe1ffffc38181c2780c18f1e8b8a60bcf9ffffffffffffe7fe3fffffff0e1bf7
  | 1, 0 => 0xffffffd0000f1fffffff40003c7a2e29faf3e7ffc00001e00003c70000000001801c000000030600000000000000f1f9f8f61fcf9c38
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 136 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 136 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 136 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 136 then wireAt i else 0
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
  | 5 => 75
  | 6 => 749
  | 7 => 1610
  | 8 => 568
  | 9 => 33
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xd361a8f7cf237f0ecef6596ccc018b3dc88aa054c84ddc3fc663084ec47d04e7b9c56120b8ad0d68b27b9e86b1475482b0404320aed017dbab2414cea91087dfa5ee940ea050111f95a4d8d39521cc5c8f62ccb18e48024486e45b7785111d9f848ec9027f12df1e7d997f187511c09172b8ab986f29dc2269f3a9e26656d12564794738612a56c95eeefb635e5252255cbc08a956554c3b51a664834c597fc64b7f64de48b7ff1b47c8a1d646e076ce41917ccd3e6650093e1184f43d74dbb636abc3132b4baf882adbd48f29ffd57128e38aca286497e826eb2b672603005f24b2f0b422a507ec214da5251c3a23a115ce4ca40afa48f50806145b0078db84
  | 5, 1 => 0xff304bf2f9c0d4c9f4d783c7f0fbd313ee099760e70f32f2e55a7b56da222d98d8ae8db4d3fb2df3d3fa0d58
  | 6, 0 => 0x15f5ad81155d4920155d0a1215531a7815341b6514d6164714aea06f1482875a148065ac14599973142c19431365c85113117ea01267e1be11f3b8e911de4e2711bd64781167b48c113c0495107a54a00ffb00f10f2f26e20e8ccaab0e1640f20d8bb44a0d70cea20d1b33590bc672780b8dbacc0b71a7630b6a5c910b51386f0a7f4ee20a497c680a2b0d6009a7c35a09a6c69008d7f62e08b0cfc308811ef407f1c28d075d40f70745bd4106cc847a0678a510065d63120559f6f204e466b604af10d20461186b03bbf97b031fab5e03040f4102a877cd02a534e2027f1db002774ee202288d7d0213c6bd01ca5ee3017391de01525a5b00ceaeb5009a05aa
  | 6, 1 => 0x2c6adad32c4077d62bedc5d12be6d1a82b80f2122b4fd7bb2b36ff312a5c416429630bef28b08f2d28557826282b08112813617a27f6426b2788365427561b7f273ab64f26d6d99926cda16726bf5ab6265dad9a264c778e26261d7225eeae9125e47bcf25e3b21e24b4f28b2359948722f43aa02290b61e228333622251084d220e16192170c15a20b5bc9e20b272242050e3be1f601c511f22d8fa1e8c28661d67e14e1d4a39ee1cf5940d1c7d73901c1dcdc11bb9f6c01b1503341afe105a1ae554351acc03b21aaa2ddd1aa7eee11a70759d19ffa78918b12143185ae16017c3a69d17bdadde1780280516e1a58416904f3f1639e49c16113b1316034669
  | 6, 2 => 0x46f8474e469d1cac4668f82b45c96b7b454ce93344b1dc644459c9ea44504dfe4425e005428b92a641c24fe0417a81cf4133cea6412e5a2d3fab43b63f699ed53e6650093e5c9acd3e546f853e26d9273df477883d7b1e3a3d6089e83d3209773bce38183b4dc3773af3208d3ad62e5f390e439e38e0146038d5808738a3565d3800ffea37bf1bf3374e35463747c53236d323f036901532368d4bcf35b38cb6358c16de352b559b3515d15234f351f934e9f59534bd92e3339927ba32fe02b032d8fab532452afb31da0b853196f5ad31799a1930e1093330c52bcb30bf5dbd302f7a95300537892fed61602e5574d52e31ba142e0e27082cc191602ca7cc94
  | 6, 3 => 0x5921043058f2bc3958e95fd558bcfd23588a3c5858891bbd5768178757668ba9575e3c9b5738c89656a5ce87564525b15600588f55d0c86855c76c0455be17105596d2f1558786625523ef8d5516c73854c10e885427cfbd5403aae053cd566f5369589f534bfc2452f4931a52ee994b52e64f7e5299c90352152a2752089b1751bce0155139631b510a29da50f8c995505290f04fe63be84e4c7e254d9b2d834d4bcebf4cf5e91e4cdceaa44cc448174cb19c2c4b70540d4b0a01124b093a034afed89d4aced19b4a9110eb4a01b48449eef863495345634941f29349221c78490e241948facd0148b7ff1b48a01ed14881e79948752c79487370324835e4c7
  | 6, 4 => 0x6c205b796adf2af36a06346269c0229069b1d2f469a4fecf69904ec9695f5e0868fc24bb68e6cb9068d6e3f068c1f05d686fcfa067fea08867f9bf3e678fa550676894d7671cef6f66427f576620894665da02eb657c3fe5657b059e64eb336364d7174b64ae828764a0a8156479473863c6577f63aaadf6639a3ff6638340f66350b78e6349454e633f992e633ac468617425d06088ba2560707dcc6059dc2c602167ff600c27185fe068885f6344595ecc03995e177c725ddcfef35dc9e8b75d78b3585d5a6c475cfeddbf5cf85b635cb370665c63d1545be80f765bca9ea75bb55b165ba8e3365b0467095a73980659ebba0d59d2cd1159cd9fd559a8c2b5
  | 6, 5 => 0x823172d88178f5c38167e3fe814df43b813c4dbb80e99d87808b1df680610487800d251d7fee5d047fe779b67f707bdf7edf015b7ecd52bf7e7302467e71110f7e296ecd7df292c87dd237517dc5b77b7da6e7a17d5079887d3819657cc585e57c39b4ef7c2cfebf7c0bceef7bc09ee87b94a7a27b91d9b57b510e757b3832d67ab043807a448ff17966922c793d2b0178add74d7840ce9777efbb20778cf9d177229c2075e60b92759cab527541bc957531cd537509941a7500b5c5745f20b4731f84b872ef6dca720778cd71e7a049712f0a9570dce03e70c44dfb70c086717091f926703bd3726f1abcf06ea0ecbd6e490c0a6d2729186c8ec67e6c42bd1b
  | 6, 6 => 0x972ce22d96deb9fb96b2a56c96053d6d95f1780f956a18639479d44294030b6093f7343d93e5afcc93a204ac936f4b5c93380fcc91dd275691b407999180cfe590f3157090e1964290b584ad9024cf4c901fc5b98fddbc2b8e551fef8e33b0768e140f508dee19808db13d348d4f3fc28d06f1338cfdd1e88b15042f8b0abef88aeb8fb88abf96a68ab6fdb68a8f49638a6234da89c441ff890ac2da88f53da388ea9da388dc16f7889f1ccb8898bcd588214ab887d95d728786fe208775196786eb7d7b86742aec8650f5208614a21a85c8a9d28507686384fccbd184a1f56584183ad78412e7c4840b915883a6829c837725b183051936826c763b82473832
  | 6, 7 => 0xa852714ea80d316ba7e9f4e2a7dc414da78e6534a6be747ea63c4ca1a5dcb38aa5d64976a5d4f7e3a58245dea560a985a555a64ea4f9b926a4dea877a4cc0af7a4118e1ea3b0f173a325f6f2a2c2dc51a26028aca25ae2bea255130da228d90da19a14e6a13783a5a122dee0a0ea9b8ca0dbf590a04df24e9fc578369f8ae0a09f63aed09f0df5809f06e53c9edb88ed9eb7a8d29e31851a9e2dbe589e158fd49cec72299cdd57e49bfc820f9bdb9f649bafa5219ba296269b77bf609b3150679b0f6c109b060d6e9affc87f9a9799369a58515499f6c9ba99df608f99bfb86499a5241a9954d9bd9948ba8d9922198f9911c1a597ca9a6f97a784889783ff35
  | 6, 8 => 0xbd279bb1bc90d928bc2012b3bbece27fbb836975bb68f927bb116a4dbaf19ca4bae3eb25baa78cc5ba4015f4ba2630fcba04a7adb9f439cab9720104b96982a3b94b06fbb866f285b86175a4b841e606b80275a0b7e51a0cb7b2899fb711908ab70d60bab69afa88b5b7e848b5b30880b4ff5fc1b4e081cfb4c3263bb3d1f6aeb3399414b2d43ff2b27fcfc3b2546268b2137990b1a27f24b16c3760b1257c4bb1242fa2b10f849ab0819fd5b04c36d4b03b1c5fafb7e472afa6f251af9af3daaef185bfae58ca3bada63642ad4bd919ace0bc6aacd99b96ac270d7babea6223aba183a1ab7a39ccab2414ceab0c3484aa697fc3a9c17652a98b5c93a8fc3611
  | 6, 9 => 0xd4d1b38dd498e716d3e5bb8ad3b9c55dd2caa3e0d27ddfe2d2517d30d18e0737d10d0270d0955ae1d043a26dd00e7343cf81f984cf61d17ccf3ea509cf237f0ecea84ce2ce31cbb6cd344900cc57b03bcc53986ccc018b3dcbe9aaf3cb897ca4cb50b6b0cacde328c9b8048fc9890522c97abbf5c8de12b7c8b86bb2c88c9ef9c7e71b51c7d9ffffc7c435a4c735eb8cc70cbdc8c6c6010cc68a692bc60655a9c5bc1ee6c51bdea5c4f74be4c49358aac46bbfcdc2d474bfc2b69c85c23f7538c21667a6c1b47ffbc15b46c5c13a2a19c051ff11c0456a9ac0166ccfbf951f41bf4b9453bef7eb0fbeaf295cbe6a2ddcbe465c71bde4ce0bbd4824cdbd3e8dcb
  | 6, 10 => 0xec4582deebe68591eb9bf8daeb54bd5deb0c2808ea667b91ea05bfe9e97617f5e96a1568e8c491c0e8253faae7ea3437e7299130e6e743a3e5fd545ae58f2f40e52f397be5069580e4b9c0ebe3c99959e3b173cee381bd0de2f3de15e2b7f95fe2a74fa5e2a22ed1e24bb148e2377910e2146329e205c197e14b170ee0f3e33ee0f1960de0ada0c2e0405dd1dfbc8f3bdfa1a9f8df7b4fdcdf682d26df5832c9dea5caa2dd3f2e03dc8f51c0dc496d0adc488e5ddc1ef069daca9668d9ebfdafd923d301d86083a6d7ebcf23d7c3da68d7abfc7fd7a078fcd79ebb6bd79de306d6bd13b8d697a0abd6524316d627e941d5f59331d5c8700ed5af75a3d55ba823
  | 6, 11 => 0xffc21017ffa8aaf4ff834111fe0eabd9fdbc5e20fcc8363ffc999943fc49e5c6fbc10149fb9d4d46faee7e76fac9741ef9c7da4ef97bf9c3f94acfaef916a343f8c13f3df87b5975f7c41cbdf766b75ef7560a7bf6ca0e20f6a5e67df61d060af61183d9f5c17eccf52af12ff52659c2f50c6cb0f3a81a4ff36d449cf2952fb9f1ea78dff1e26265f0a367b0f081e7dbefea6790efca198eee9e1427ee8d8171eddb106ded886f62ed2150faec8c0939ec562945
  | 7, 0 => 0xb0603e90ae68dfb0a9cd3050a5f5c440a2632930a200d4a0a0f27a80a01adfb09f0a3aa0992a5ce095537f9093db6800931d26308cb9ce108c04d1d089d45b60895d519088ec9d5086df8bb08359101081475360812e9d207c6446507a1618d07983db60742b3f4073325e006dd0edc06d1977a06d133fa06a947f10674bcee06675ff60620bd3c0533fba60519782504d064d1049fa28c04715e16043b1561042404050400d1a603e6f23c03e0152903afd0810371beab0356e6ee02e65fec02e42d53029724fd0275f3c10265ec6202463e470230f36002120cf801d71a0301b60d150195105a014b190800bcc88900a53ed90031cff3001528ba0010041b
  | 7, 1 => 0x165a2db31654102915dbd96f1585bdc915613a26155737d0153d41e015303b8814fe15a014c6440914c1c479149a4ea11479800b1467615d13fda56313c8ca70138f566c133bd6551327ff7b12f5bc5712d14cd912935df61290fb0a1229b72711de4e2711c9fc5911b4999e1182c6e91149c092112b6c9010e7a1df10e2c1d610dc4881108dfb00101cf3100fb89c5c0f9da3060f9a581b0f5e8c8c0f52f7e70f2fe9290ef0a75b0ee8082b0e68f5ce0e5684bd0e5350640e2d42160df384db0de54b1c0daeef0b0d4c56d90d3162b10d2ccb870d16ec7b0d0b66250ce474970cd494d50c9328990c7d955a0bdf8fea0bbcbd3c0b7a8be00b70e1e80b66943c
  | 7, 2 => 0x209b8874209a73f8205a757e204e5a731fcef5c61fce16b31fb5a0c21f6c42611f4ee6cd1f3b6d031f3ace2c1ee037e11edb94fd1ec8cee61e85d81f1e82e74f1e7075b41e6e6ef41e67d1a11e4065cd1d64beba1d0c61251cc999b01cbc6c011c8ff6d21c8277381c71cf231c6ef0421c54452b1c0377111b9b06e31b5aa7ce1a939d131a76b50e1a28899f1a19db761a0397ba19ed676819eadabb19c5b03619b3ae6b19814002197d4651196dac1b19615982195708111947f11a191c8807191079fd18f4e10a18b26e2218aea8d418786d7f186b8f5c185ae16017c41037178ff243178afc101783d36c1769b970170706f516e4f06916a0d74d167ebc1d
  | 7, 3 => 0x2ab1ef782a20277c29eedcbd29ebfa5729c950112988c78b2980a02b294cfc67291ac24328fd6a1228e9a04528e07b212885da4d2871e97b2841347c283c9c4b282e0aca27d9dfbe27872db92737a5c42732ef802726dd47268316fa2678a3112624995025fd7cc625d1910e25c5d19325b4bc8e25758de3255eaa502549209624de429724bc32c924b3998824795acf242a74e02403499023efb985235f17a22357c9232346b7372343ced9233bab092307055e22ef836722ed3636228611c7225d60d42254b62c223fc74c223bfdfa21b9d61d21b82f6421701c6821677a512153d2f2213b8299211bb97220ffcf5a20fb4f1320d4f75e20b14afe20a83bda
  | 7, 4 => 0x343600b633f8b6f933e6190833e033d933de028e33c4485d33b8069c339a4d6d338c9ad2337098c0335b2d88333fecef3330131b3314e751331102a832ac8e81322a4df631f3ad76316e3c87314f8557313d76fc312d7878311656bb310ad0653107d3ae30da716d30cc38d730c2219f309fddbb3089219a302c87ea301c9a442f93c7542f8b2d892f4bfe372f244e602eb3210d2e51c96e2e1f778a2ded15fc2ddbe4da2dd5e4112dc672312dbec5b62d9b9f0a2d505d862d4ca52a2cfd4cb22cfceecc2ce1c72b2cbfb75d2ca651be2c9c3fd02c3a514c2c13df762b6d142c2b4d82e32b411ce62b410c012b3290202b180f542adf7d9b2ad101ba2abf74ef
  | 7, 5 => 0x3e51fe3b3e4848ff3e4585ef3e066e433dd895033d9a70b73d6a1e6d3d1bf2473cfbb5063cf600ea3ceaa2313cb7623b3c7bdb083bd43d0c3bc37a773b211b733aefec363ae45aa93a9deb413a70e42a3a6372fa3a5731083a46f6ad3a3c7d6039f7320a39f5ae2a39625787393a51e63918d83839049e3638f9f1d038e99df938d2815e38c5ae4938c12eb938b7381e38a186a63872f208386957cf3818a633377ea137372044ff371be02136f0ecf736e370cd36aff7f1368d4bcf36756b8536727dff3631bdba3620a03035ac22d835a3ba78358f846f358231293532e67c34e70c1f34d1c21a34c3851934aeaf243490cfe2348ee9a3345c48993457b942
  | 7, 6 => 0x4a7deab24a06e3244a058ddf4a04c69849b03c2b495c4e3949415d6a4920c15748f9d24b48acad094860daab4852601f47c09368476941ba473a6d9246f8474e46aab0fb469f48884646e00c45ef867045c9387e45b799a445b5059c45a4de7d459ded534591ff1b457ce1024566e491455b333644bb846044b0b53e4452ac3844408d8a44242da6441b4f8143f9671443f8662a43c5ff0c43bdd247437f917b436960f942fccdc142f9159c42a5c7fd4295a5d34291efc2428e0b19426fdff4425f791b41f44f3541e9b0bd41be98b941a44b1d41953c0c40e06b1a3fbcee743faa646c3f96f1e83f36e8fe3f120aec3f0915563ee60e733ecfc2983e94301c
  | 7, 7 => 0x53f5d5fa53dc75bd53d9ee5053d6fdcd53c48b95535d66b753505252533492f9532862f0530f7a3a529decf752996d67528577355271f78f52678ad2524b30b652368d0152152a2752084b2c520551e451d54e51512cff1f50fcb6f250fc017750e477c750d9319f50b9f53e508168075073a0254fa75aa14f968dac4f5a6fd74f0a1a614f09552f4ebf4acd4ebdb7684eba6ac44e4532634e2ff7f04e0048744deb64974dcf06ac4dc38ab24d7f9ea74d583dca4d5415874d4c66a74d3ae2364cd3f7294cd2cb034cc3be474bf1bf454bf0c2b24bce85a34ba363834ba266b94b9779ef4b5abdb94b550f714b3259c04aee95694aacdde34aac3dc34a84bee0
  | 7, 8 => 0x5e33dae15e0dad8d5e0044cb5df721f85dee6b6b5dcb1cfa5daaf8da5d23ad855d0ef6f05cf927115cea96295ca38f0a5c7639715c1389b15bde18315b96d7675b26af105b212d615b04d3015ae5a6b55aca5d735a656b815a5f46385a1effc559f313b859c808ea59b0e45a59166efa58dd2e8f58d6963f58c2ef5958acce975874c9ef58612ef1580cdb3c58039e4a578b575957712c1d5758aa3b57106ce856d73f1f56d1b67056b1551d56abf8c156aa4098569dcef156590b955627b96c55fdc57d55ca7c5c559bb92555784b9c5539a68b550f9dbf55073dee54f23c2354d7b0a454cd266354acc0f0548cc5b55478803b54649e7a545b3fd8542a9fec
  | 7, 9 => 0x67f8c41b67f1d26067bd3c8767b873c3679b211f6773c1ad676e9c47676e54196768cb3967287a9766c0728d668dd8d96684cbfb667cc29c6678e44966606e586653a3d96567abd6655c4e5a655534b064f8c5f064f1c4cb64cf6c3664a6aa8e64794738646166ee6430b85d63d803d463d06082639d7a816397fc7263965c28634e7c6463290d3863071a0762bc2e5c62adb27b6245d47961c762736188f980614a3f2d6131a70f611e7923611e602560e5b7946092d94660624dc7605c2bfe603fd012603482b56013f4556001d5a75fbb47935fb3bc025f8fd8525f66e6445f6459b65f59a4cd5f165cf25f0fe0325ed778485e88f3ec5e6437225e3abfd9
  | 7, 10 => 0x7312259072a64171722f62307224cbf971fe46de71ece1b871ebea7c71cee00e71c2dcea71afb552717d774a71541dde7114f9d67107bc0970e8ab9670e551cc70ce63767079b34b704a659070176ec06ffd07f36ff02cf26fe1c87b6fc2e55f6f508a4a6edf7c9c6e07b1dc6de2735a6dd70a656dd6706a6dbdca856d19a2926d07b0436ccf66e66cb455396cb44e0f6bee9c076bad69396b9ca6a46b64eb456b25c63c6afb3f026ad963c86ac5e7666a94442f6a5914646a51184f6a18a62f6a161b426a0f01a36a0ced6c69d7167669bdef5a6991695b69904ec96986998d6936cf3e6930df5d691e0169690d16dc68ff83c268ddca63689eda76689777d8
  | 7, 11 => 0x7f5b88137f295a5c7f1dbf9e7eb814087e9f37be7e9e811e7e5eb0787e151cff7dc7732a7d6e9ad67cf100207ce0be447cd8a32e7c85f1297c5a9d587c1ebfe47bd9c1ce7bd8a2127b8055d47b7c8fb07b6b9a107b09e3c77ad120b07ac3e1087a5716df7a0b8ded79fd2fbd79fca0137928d933791a8997789e7b0c78826ff6786dfc59786c56f3785ddb1277e54d0f77c666a777af2cdf7787b707776a2b5377397528772b419d76eef22276e595be76d37710768b955476790efa766a83c4763e94ea760d22297590c5d1753c1a0574fb6bb774f44fdf74d49ade74d2ee747480d24774730a6574391d8f73ff5c9c73de7fd0739446207372295073136499
  | 7, 12 => 0x8a6234da8952d7948928487388f6710c88c3bb4f88b703e688b3f384888b0dc6888486d1887b09918869664f883d2e4d8820d24187fd75db87e29fff87b698fb875780d2874f8de9874a584a87436f18870c485c86c5e433865fd91e865f7def86453eb98609f05b85cf5b4385c3ded685b1d8b38574e552850561f584f316958478742884135e9583b377ea83b31a7d839db7c28369a809833c7e9483079e2782de378c82771924822a5526822349e281e1d16381cce06b81a6e3df819b4b0881975c238147aab08146daf5813c4dbb812cbdc38128f3f380d3e75480c6784c806943d18065b4078061f03280583af680500fae804ec87880093cfb7f8b3725
  | 7, 13 => 0x93593a8c934ff48a934130199340ec70933aba0793384e8a930bf36e92f469be92e4a40692bd2e2e92b6846892646ea3924e31199246ee2f91ffdd0791b813ea9180cfe59118537990f31570906c057390103a6b9007e3a18ff96af68ff3586c8fecd3158f909c258f8b65ae8f8ae5e98f7d1bab8f69047f8f577a9f8f4ddcde8f476ee88f1da2788f04a80d8ed88acd8ed298248ecc8e8d8e7c98558e6302838e3d634f8e26e5f78db72a9c8d9575a68d8425078d768f3e8d3aedf48cdcc8df8cbb13f68c8fab938c7cbb378c3afb688c1fd64a8be58ad68bd6858c8b90331e8b5455de8b09c4428afd5e458addff2e8aa2abe88a9bbefa8a70cca28a6f105b
  | 7, 14 => 0x9c6d66999c224ca49c0945a09c029e899bea9eb89be75a369bce6d3a9bc290909ba462de9b9a956b9b9703f59b6995939b0132a19aee5c629aeb76b19ae4fffe9ad2e1509aa049789a84bbe699ba47d0999b87279973b2d9995d02aa9911c1a5990ffb6b990e95b298f5fe4c98a20661983b3f259836ef2698267747980f33cf97fafd0c97cd170c97cc689197c30c2d97b0ed7f979e95799783268b9773f442974998829747c874971f8fb6971329b996d0132196816d65964c72dd96305e1095feb81b95c7433b9553881e954d6df6954a07bc94f0f1fb94ef27db94a95f5e9495692c948a0f569481e9869413414f93d1892993cfe37993a98caf93a2254a
  | 7, 15 => 0xa7070867a6ea9da8a6e4eccba6bea662a697cd48a6768364a654376aa5c97b4ea5c15860a5a85f83a5a64e1fa57ee11fa5789ecba54714f0a4fe0575a4d35194a4c7102da4b7b929a46581c7a455c670a4132b1aa3e292d5a39c9fa5a3731f65a2cb4a5fa2b556fba28a69a4a2845a4ea26fa34ca26c1df5a241a4fda214873fa207c741a1d18e73a1c22db6a1405bb5a13bd84ba093d74aa0855b69a0840dbca05bb1f0a03f4d48a017d7709fd92c0e9fbed9729f7bf9f09ef32a5d9e50b2d69e39f6b59e33d4ec9e2dbe589dfb72369deb9d439d8462029d4e037f9d3e8f329d3c54e89d1ecbc39d14bd429cf397af9ca0aa3d9c87a5cf9c755d789c6f382f
  | 7, 16 => 0xb176d427b1200722b08e6291b03b1c5fb0316723afebb45aafd5efccaf7e5c2daf6a54ceaf552038af470c66af2514f9af16b136aefd9f21aee9412baedd696eaedbeef0aec586e0aeacd1bbae7b8c2cae448bcfae1bfba2adf95653adec394fad3be70cacf6fa26ac8550d0ac803bb8ac203c81abf9e0bdabe61769abd61055abbbc2b9abad731dab9c9261ab65e7feab4e691bab49c28aab33e817aaf7e2b6aadb85f3aac2157daaaa4cddaa9f5072a9f55f67a9c34916a9c2e99ca9c107f7a9af619da9925c3da98165a6a9744f92a9096323a8866956a8255610a7ca9047a7b0650ba76b4f4da765d7faa7352dc1a73369e3a721479da71f6b9ca7153f15
  | 7, 17 => 0xbc3b9256bc1d1430bc046001bc025941bbecc5edbbe6e79bbb623255bb38cb2abae2f06fbac8c448ba7dee50ba74eb27ba0abab5b9dd9279b985498cb9720104b96455b7b954389eb93a9098b9238bb6b92347fcb8cf998fb8b4c543b88ec8b7b8847b2bb858c9e5b7d3b0e4b7a8f6efb7978207b7901f62b7709eddb763de43b7401fceb73d5cbeb70b5daeb6b07254b66db2f5b60754e6b5ff4747b5e1844eb4c69b10b4bd3eacb4b27f72b46b6fb3b466e83ab448d8a7b4122ae2b3e969ddb3bfa749b3686ebfb34d471eb32aaabeb301dfb8b2f88354b2e664a6b2e2d239b2c54eaeb2a00218b28e60ebb289a542b23ccd8fb2346270b2077215b1838f47
  | 7, 18 => 0xc5333cdfc532c1fdc51c57a0c4f17c22c4e571b1c4c6d9cdc4828b8bc46e9559c45b15b3c43bc065c405f0aac3d59e60c3ab3cffc37b4137c368bb42c3499464c319e2a8c2e53db0c2cd95ebc27935c8c22b236ac1fd94bec1fb6626c1e9fd2dc1964000c18ac36bc146f4f7c1438dfbc10adb92c0daa184c0a7fd53c06ea26fc05c88fac0532c96c02871dec0250ef6c0210169bfe96698bfe01b33bfcdd77abfb0bb14bfa287cabf8fc338bf851e63bf7e8ccdbf666733bf653cc4bf52f044bf4c19b1bf4284d4bf209b15bf1361a9bf12365abe45354bbdb9d175bd9047cbbd5c6ceabd4cae9ebd1b77e4bcfe4169bcf80b4bbcabe3a9bc885194bc4e049d
  | 7, 19 => 0xcf1ee104cf0ccba9cf0226d4cef97211cee27a34ced3b44dce965aa3ce846d20ce4aed5fce2b48b1ce03d2d9cdefb0f9cdd100f8cd745328ccffafb3ccc52a17ccb29ddfcc8ae98ccc7a28d9cc5dd503cc5b0663cc32a41fcc2a050dcb94d994cb7d8f0bcb7c3922cb349801cb147ab7cb127958cb066303cafc3a61caf0ddcccae7dc61cabe2c2bcaac0d7dca9136ffca809efaca546425c9f3d846c90c165fc8fd6fb5c8f98b0cc8da031cc8c589dfc87c4895c87a937dc86fcb15c85530b0c77fe4a4c75c52b8c72a8082c722c4afc703088cc6e0e6b4c6af14d6c66f5291c62abf24c6073181c60482a8c5f87b2fc5d82793c58dfe2bc5825014c53b428b
  | 7, 20 => 0xd9e0ee8ed9a61628d95bb36bd8c624d8d8c3bfbfd88225c5d85c64d4d7ed1838d7e15ad0d7db0a89d7699237d73f0427d734ab98d6de9e40d6a4388cd69eb6ddd697a97cd681672fd60e0d7ed5e6dcbdd57fac65d558a97bd533aff5d52765ebd4f171c4d4afca6ed4887a32d43a869fd40806fed3eb1e9ad3cbe778d3c51035d39eec29d37217a4d35d4250d3400d25d33a7929d2f50777d2d4b27bd2b65212d2576f66d21b65e2d21a4e1cd1e84d7ad1d95c54d1a93217d1a82bdbd1967357d18613e3d17926fdd130e37ad10ff778d103d0bcd0cfa936d0c92ac9d0a4ecf5d04078ced036d7eed01c1dd3cfacdd5dcf73c5f6cf4adfebcf38f447cf26d599
  | 7, 21 => 0xe10995a9e1031c54e1028565e0fd4b46e0f74a87e08cffe9e068b406e04d6edde043c6e3e02c0c03dfdf702fdfb96348df99d6a4df8c7657df4f26fbdf43e0fbdf26c378df138139df0bc77bdef0ce67dee4c313de9849e3de7f0b8bde7d5890de77e4a2de53bb01de49630fde1ab4d7ddde2f58ddd7afc3ddce8d39ddadcb11ddab454add6aec7fdd2adc35dd076004dd06e3d7dcfb68a8dcf66048dc990143dc93395fdc8e32f7dc7360dbdc5f3d6ddc50c1e7dc423288dc15be7adbff3966dba4c9b0db5b64bfdb43c94ddb34dcecdb27b5cbdb24685edb1db9b8db0d61cedad3c4a1daa7b70ada7ab10fda61dd2cda50817dda46e11dda07a48ed9fa4268
  | 7, 22 => 0xeb222eefeb11f757ea698b8eea5edef2ea363b9dea2ee938e9fc7aaae9dee59de9d791d3e9b9a794e984acffe97494e8e94bd022e93d90ece935373ae8cf8ba4e8bab8e2e881f5cbe851780de818f2fae7deeac6e7d853b3e7c060b3e7bd6f55e7baf5ffe75621b1e6ed781be6d3c175e6c7ab20e68f2b45e626c786e5f2c308e5e1b3ece5dccf07e5b161a2e5ac919ce542f83be53c0412e4c24696e4a90531e4a63fcce4966ad9e48f5f95e46f7636e4247936e414a759e40d1f0ae3f252bee3dc344fe398d376e38f2d78e37f5dabe325e968e2d452cfe2d1c9bae2a3a791e27552aee26c0d58e262d16fe24c29f7e1f74cd8e1f35799e1c68e82e1ae5cb2
  | 7, 23 => 0xf3e6b4a2f3a9cb55f3a1c7bcf391afcaf3733036f37209e4f36d449cf2d81a6ff280ddebf25261f5f1f25b1ff1ce1097f1b3849bf18e4e24f1745549f17420e8f100029ef0f73096f0c49457f0bfb9bef0ba83bff05a2f33f0546a64f04f03a7f047ce9cf0296f4defb0ea66ef7db586ef2545deef015542eea3fb69ee9542c7ee8febc4ee88cfecee80ce0bee803053ee792fa3ee488463ee3f27ffee36c9a5ee12c54dee078a72edf34286edf00c4cede6024cedc50542ed8b3320ed75d9f5ed6973f8ed07d4adecf958ccecc5cb2aec6e369fec41d777ebfea1f0ebf3a490ebd9b4cdebc3e23debbd167bebaed3bfeb7e1f2aeb755e19eb5f51f7eb406b8f
  | 7, 24 => 0xfdfcb7e4fdeaed64fdaefc54fda7dea2fd676c26fd3ce5b2fcf84403fce56d7afcd0fea1fcaa14ddfca924f9fc8bca0cfc37fc8cfc2c86cefc0ef661fb9c1d90fb91dc83fb50f6a5fb3e6e67fb31eed1fb2bdc30fb2abd33faea6e76fadf8f30facfb439fabf7c7efabd7400fa5b25cafa4e962df9c44b15f9a773fef9701c44f9007620f8ba995df8b23fabf84c9415f848f742f82e5cddf821a1bdf7c6d136f7c46fa3f789927af7813a1af77c0b91f75bf337f75b3d8ef739e369f6f4ac3ff6f4507cf6b5bc52f690dbe6f66671a5f60c94a5f608b43cf5e05daef5b4f1e4f51b09f5f4e8dec8f4c296b8f4b303e2f4a423e9f42b60c9f421cbc3f41c0488
  | 7, 25 => 0xffff0634ffd9bec6ff945926ff86098aff240c18feb52632fea4321afe7e7e7afe5df694fe24198c
  | 8, 0 => 0x1917953718bc18ae18b98c20189246be179ba568178028051741648716c885cc167ebc1d1568bc1b147be17a147387c8141f8fdd13b478a2133606d9131d3b5412d88d17122bc8a911c9fc5911b6e00f10eee49c10dfc44d10af5719109989db108a8de81026e8da0fff73020f970d4b0f52f7e70f1faec60ecd7e060e9187990de1f81f0db3a33c0d4c5b2b0d359d660d31a8270d2c2e290cd4669f0c5bdf350bedd9ed0b8bbf6b0b6a5c910af1fed60ae68dfb0a9f6c030a8231890a5133e109efeca509d69a7109c8d28f0907828d08cb2a3507f0d02407a3890607852a5a07540f0806940e5505a02dba0545f51c0402104d03e5727601737d8800f26ece
  | 8, 1 => 0x387f886f376a4f6936aa157735db2393352ef43834d1c21a33dbc03533ac49493354954533513a60326fbc013265f79931c32ec331c1895d31b30d7c315f0dca30bf5dbd3069bd2d3044248c303ac8283028a97a2ff1212a2f6254932ee5f83b2ea7d59d2dbb214e2cf45da32c8995d12b5379482b180f542ad2a9b42aa950482a5066c52900b4f728a5bcb4268e2ccc25029ba324f1d90e24ba3ed6249231972232fccd21f40ce0214704ca2085ba6f1fe30b431f505e561f28e87e1eb180c41dbf2e791da0f8bb1d43fbd41d42c60e1d291e511d22f2e51cc1ea541c1160c61c02e4e51b9b06e31ad3e37a1a3039c419b7803119b15e6819959b0d196926bf
  | 8, 2 => 0x52652dd5516466395123e0195111b384509cfade4fed6a864fc5f4ae4f85907a4f1c75a54f01e97c4ed13bb34dcff4e94d26bb934cfebf194cae6cf64c8d80f44c6125d84be20cd84bba97004b0d46544a93910d4a258bc549c137dd48be36e948a30f48479295b946d9577145d1eda14541e848452bb7f64433319843cb0728436b49e542ed440f42a809fe419260b7417604ab414c6349412582f0409f8ab4409e34a4400015073fd89f2f3f643da43f521ef63f1911403eca17bc3eb72f933d9f9c853d9cd9ed3d7b1e3a3d41059b3d0bb5b13d084ce73cf2ea2c3ce83b323ce7d84a3cc117773c8ae61d3c5cd0913bcc4b8e3afc16493a9cdd1a3a1aa6c2
  | 8, 3 => 0x70227bd6700149d46fef2b266f36b6b86ea16f056e3ca8b56d97aec66ce0bd3b6cd46e566bf5ec266bf2d3266be3cd786aeac5db6a866f276a75398c6a314b0769904ec96940e6c467712e0c67416bb967360e8c6716b4736502a58764ede01564bb1a68644d15206438425e63ff7f47630363cc625e958d619f6a4560f5b64260c081b7608a602b60364b426013f4556001d5a75fecffb25ebd6c475e5337df5e4f53365e471a635daaf8da5c5597f65c0a89655bf8a09c5bc1505f5b8a9b545b7badac5b5cf9ab5b1760205a9a33625a910ab555fdc57d55c46a99555e780a552f3dc755239fa453d9ee5053ad13b65325690852d41b9452b235145271400e
  | 8, 4 => 0x8861fe138828e6b7881c49d687abe572872633628646d6de861a5c81859d96c6857f377784d2c17584135e958402ce3784013fe783b31a7d83490ab082fc9636824f20f6824ebd7681a2fbbd8124f5e781127705810644fc80b185228077f719804dee4d80067e947f2d59fd7ed5e67c7dd7bdf57dc3c7c37db0481d7d57e2b57c22c8557b9abeb87b7c8fb07b4367897af98ef17ab727867a98c0657a076bf279fc07f6797a4160793e99027937382478e4f5a278ba6f2e7875cd7f7670aa4e764d3db575b7bbb075a33707759045d874e1c74f743822d9742c1b0373f742fa73d320ba73ca1d9173be14ec739f2b3973793d247278be2071e3fb21712a2db9
  | 8, 5 => 0xa9536d8da8fdcabba87a7848a6cb0c5fa6bea662a65d0717a64e8b36a643b4c5a61c3eeda54e664ba4c92733a46729c1a3bebdf8a3ac4ce7a304b735a0bdc9859deb9d439de491ff9ddb52d89dc6e8679d717a869cee05e09c4dfd449c26fc249bca85189bb803d99b87d20b9b4c7f429b237b5799661cd8984600d19839f57d97a2ad88977c745d972ce22d97181da995cb9afe95b97c50959764f2958aec45956af0e495546bd094dbd1b49406f9df93a06ffc93080b4c928a0576923c7675917f8e9790943691903af60b8f95124e8e3118c78d8425078d29a2818cc74a0e8ca877188c8fab938c0b847c8b9a7c8c8b3625d889941c6688c8f86088a3b6dc
  | 8, 6 => 0xc90dcec6c7abb727c6dc9e7ac66c1ee5c660988fc6579413c6457565c629c73fc5547d17c52d073fc492f2f4c3753fb4c33bcbb0c2157f87c18ac36bc169a7a0c1522335c11b76cfc0edcc81c088584ac026c9e4bf75efa6be769f18bdf4d4f6bc41653bbb553d6fba322c81ba11faf3b981579cb96ac126b9653685b940c30cb93140c9b8db3bf4b8b4dfccb8793e82b806c79fb800f691b7f96484b7b328feb7794bf6b6b375dab5f481dbb5e0fc76b535655eb434c19ab3ef6d88b3c7f7b0b399a266b1f1f8aeb19e29acb1838f47b0b06ff8af8e44b8af359018af0a244eae08364cacd99b96aba7945fab858806ab478d89ab08b705aac987b3a99d0106
  | 8, 7 => 0xe6918e0be6527f1ce62388c3e5685c65e5563db7e3a3bb46e3412cc1e2d5d295e2a22ed1e286305de1c02f6ee08821eae042b81de03fa7b4df1b03fddf0b1436dd44ebefdc9be9a1db0d61cedae1e332dabcacbbda5501c4da067d68da025fd3d9e2caf7d99ad6ebd963f390d7c5a81ed7c3a15ed753c3f4d749a837d71460e3d6a4388cd5be2d13d58f793dd5053b33d4034cd6d3f12e28d358ca24d308e0d5d304bc80d271ba71d23eabb7d11942a1d03a22d3cff609b7cedaf033ce63f497ce1b7673ce16f6e3cdef810bcdc8ba32cd52d7cdcad7f953ca965058ca93785dca5896e9ca3cd449ca37f440ca317aebca1e5d15c9ad816cc972257ac9123a57
  | 8, 8 => 0xff89d50dff652815ff257e59fee73185fdf4a2a0fda7dea2fd95bff4fd1304b1fcd4c3e5fcbe9363fc4e4806fbe33d83fb1f7172fabb6945fab21684fa359d84f98cef47f8ec2452f85e47c0f8037aa5f7a272fef779aaaaf75ba0adf6b00b97f63e7977f42e45c1f3c7c4c5f36e4cfcf1de1c4af179c596f0715766f071128bf029aa86f0052a5bee18b783edacebaced6973f8ed03ec8bec85e6b5ec854585ec663512ec01c0ebebe13684eacf38b1eace13c6eac36ef1eaa4b7c1ea5d0618ea36d74ae9f6ba3be892c0b4e78c552be7311744e72b167be6c3db03e6a45857
  | 9, 0 => 0xfe971ab2f9554771f92dd199f61649e1eab44034c708d5a6c68acfd0c43bc065c0a94172ba47a138b749d50ab40748eeb158ad0fa4234630a0e187959437159c8ff96af68302b3d677cbd18269904ec962a89ff75d017f514e31041e46d9577144efaef6448b58423ef2c9303d084ce73ba45360196926bf1957081117a485a00bc67278
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x68804406000000c02880c0000004071018011835481304000004281c40600000c130080c006c10a84181470d5350814018e28a6a1028020035500008c000020a1064181461942040e4018a0346a1028020065081038c10000010a01101c60d82040640100000000000060010508038c08000018005101f01192540e4000000042818406000001003880c00681202098280000214c0203002304081c6091c20406039004000002460101801182040e301000000501c4060035114204c10006a082051828011435081304
  | 1 => 0x10207024602000008542080800c629280980000004200620200034408246020063141424c0000000000000200000028022000000042804400004540a038c000084a2a07180000000000e103000008a81c4040000114204810000020060100000004000e20300230649906040046085320c09b8a2a2840a0080108320063026ca280b1028020042094038c08006c82c4098200108058c83020000005004406000000930080c000018001101800000480c203001aa8a10260800000d002480c008400c071810000043009203
  | 2 => 0xb19040400000d01048140080a2a0718000105531013010000000012206000000030040c000029882901001182040630100000010244080000041038808004a90a0718000101059093000010a8681c60000000550388040000000060818000000000000000000b2124000021402038c0000001aa091010000025412202000006a902408004254c404c00000021007101001143508130100000a6202408000011403880800000040510280000350812040000042a00400000010c018808000000c07101000000540e204
  | 3 => 0x6400c4040000002038810000022a01100000004548120400000681024060000000038410000100c071808000035402200003188080c602000005403880800000040910080119058813010021a01014600000000e048808000d298809808011405881301000000101c4000000006048808000000409100000d905881301001b20b202600000180e048c04000000042881800002500e2020000020a18404000001620481000000000708100000204122040000082a184040063101028c00000001c09102000002040e204
  | 4 => 0x8081c4080000041420808008a02c409820000000002103000000101c40a000000202880c008c82c6098000000320122020000060004400000010503880800000000000100119058c9300001a80b10260200000c1038810004c81c091800014d531013000010a010246000000016430808000702c84980000d8514813010000000014206000000023040c004c82c82980800000000a10500014070246000026415038c00000029082901000004540e20400000a421a4040000100008800000021a0110200000000c1103
  | 5 => 0x40a1a4080000000000004000021809101000810180e301001b04080c6020026416434c0400001020910080002018123010010a8a982600000000032440c00ca10209180801193240230000000a621240400001050488080042a0207180000d805909300000004808240a000080e048c04004292a071800001a350813010000062a1040400514d4204c04008c82a07180000000000000600292a62026000000100038800000021064101000d535081301000004a8244080042402038c00000008205102800004500e204
  | 6 => 0x209904040065509038c000042a1a01180001094040e3000018a8a102602000010d038810000d1020718080000104122020000407024600000000e048804008681407180001942040e301002324a81c600002154c404c0000c622a20980800001040e2050012a0101c6000000012104814004c82c80980801944040e301001b0408246020046416434c0000a2a2840980801152140e300000040501c60000000c104881000c621201180000d54508130100000800144000063115204c00000002c86900001150080e300
  | 7 => 0x4a0244040046481038c00008081407180000d90590130100000429904040063115204c04000019264101000004350c2020031a8481c6000045501038c000080a98849800010d4540e3000031a8081c6000021515038c00000021840901801944040e300000040b2126000000055038808008aa12071800000202812300000000501c40a00000d42148080086a2a07180800000008010300034a62026000020406048c04004281c091800000605881301002b040a0a6020000108304814000000000003801582050d301
  | 8 => 0x8081c400000010d204800000021a051000000041402201000000000c204000000e048800000001409100000000080a200000006a90240200000c5048808000029a84900000004240e200000008480440000000d4204800000000020882800004540e201000006080c4020000115038800000000009082000000010c102000000101c40200000003044100000000070828000000000005000000100c4020000016404800008680407180000000500e204000008082440800000c9420808008c982051800018c4240e300
  | 9 => 0x4281c4000000101038804000010a80900000002040e201000008a98a4020000000420408000029880900800004548120100000a6202400000001503880400002128090000000000c11050000000082204000000603880400000008088200000000c8102000000501c40000000d4204804000022a60900000003040e201000006081c4000000085048800000018a07100800002540e200000000020a2040000015038800000000009081000000010d1040000000200200000010d008800000022840900800000010c104
  | 10 => 0x18820400000164048040000182091000000020412200000008a992400000014d4048000000000868810000001812201000004081c406000000020440c0000000090808000041501201000006081c406000010d03880000000000508100000204c52010000040a0a4020000041038804000002c409008000000081104000004080c40200000c90088000000102869008000043402201000000018a20400000c1048804000000000004000003040a20000000000042080000141424800000010a86900000004040a200
  | 11 => 0x42000000149404800000002c829008000005841201000004081c4000000041048804000021a03100800004544120100000a621240000000d5104804000020a07100800004340e201000008681c404000000000841400001820510180000058c1201000006481c40000000c5048804000002c869008000000085102000000b102400000000030041000000006008000000000c910500000a4a1a4000000000324408000022a409000000032412200000008080c402000010d32480000000004088280000214c1200
  | 12 => 0x1c2000000000404404000000003080800000010d10100000001922000000000404400000000009080000000010d10000000000042020000000038404000019201101800000440e2030000020a1a404000010930480000002828690000000214c1203000006281c4040000016324800000028a4090080000454c1201000006a902400000010d304800000018a011008000000109102000004881c406000014c414804000002c6090000000404c9200000008680c404000001631480400001a820900800003240e203
  | 13 => 0x4288000000001051010000000102200000000030440400000008488000000000411010000000102202000000002840000000006288080000000c1100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x78582a100382828130904400100283c1c0606830160a048200e06028100000018080200
  | 5, 1 => 0x1409c4c251208c4421000803e1e040343a0609800001c0d81c00060106800190c0002e07
  | 5, 2 => 0xc05e00170b43e2c158a85207
  | 6, 0 => 0x2612c94492400c8e46229108642208a4803f1f0f4783b1d0e470371b0006a041a0cc6431
  | 6, 1 => 0x3017cbc5d1d010085c2d8d8645a2683cb2582b8d0ac042a9503c5029948a25027938724d
  | 6, 2 => 0x3991c8e1d391c4e06f1a1b8a06d36074d64a351a4d03233998a2653218c7260311686461
  | 6, 3 => 0x441890e4907994368642a10628341205007f239f8fa7c3d9e86a79231e0ee323b1d4e85a
  | 6, 4 => 0x191106891221401e48242406804249a91e8f241691c6934a34d6500da30648b45224b26e
  | 6, 5 => 0x1a145389b31a68826e2d0e01e724ca60929702124009630a54f25907a512692020c8b032
  | 6, 6 => 0x79894c5e248f068804f11046a552140b45051a888ca12ca813e361915cd29e018113a5a
  | 6, 7 => 0x58160786a1481c640557ab95a042d9214a6b562ac64aa54aa0b2642d154cca74e0c8f466
  | 6, 8 => 0x26910f0075b29408345a8101e32211048e345a2cd4434051b4deb24aac46c0424124c63c
  | 6, 9 => 0x22bd7eab531f57c0d2a98138715eaf104bb5d1a4fc6908a20226f5195d720f5c0f16e70
  | 6, 10 => 0x529600032632a0e4c52425516c434b0c4c325507488312418caec222304966923af98078
  | 6, 11 => 0x3733196480792194672b17870bc19130b0c002244781a64a7868971bb1d903403b1c90b8
  | 6, 12 => 0x68828b03107910bcc41c2ed3e5a05b419e5e3d1601ece4b9255ca80011cb061669043634
  | 6, 13 => 0x19360b4d71e35dac346a8d1a85e4e31da67a078c8b8d22c0c5587e02321863223920a264
  | 6, 14 => 0x28a78906c300d0685a2d1c9bca464b74cc951a371b6325b2b5b46d192707e3218a3882d9
  | 6, 15 => 0x300e4d24773991b00073349ca4d4119808db720c8f06d2338dc45870a2dc0df212ece824
  | 6, 16 => 0x6019098322c00cb044281988c50749255a5a242088e632883d10047401c68492d324fab8
  | 6, 17 => 0x7bb86e5a723b56c5a30a5498cb76164f4ec4e11d260a45a2dd6397500c72711a168b452
  | 6, 18 => 0xea15eaf41f94888f324300a0a3622b9e4070dbc4bc473bbc09244193bc723208b61cce7
  | 6, 19 => 0x3f3c8fcf902279acf81a294c012253dc3e8b7b33d3c002f1694a502434984344f1601e34
  | 6, 20 => 0x3816864491cbb5845837a78c8957e3eccc607419cb4772b1109a3407985f49678010d43b
  | 6, 21 => 0x4d09c88047316a03002d09464cb7f9f4f01f0f93c64fe2816810db6994088e77e8e40ea5
  | 6, 22 => 0x1b9c844e22d11d3c342c1206480271109c8b24194085a558d1107d4710cbc7a459a91632
  | 6, 23 => 0x1061925e0b048195a044445bc08858
  | 7, 0 => 0x8bc2e2d1586c50686089c3224be3aada2310878e61d0c86c30ca8b85992143484c220e7a
  | 7, 1 => 0x92194db2328b58a06d914861b205f2da3f1e374763861329bc831b4583e340f8d4662118
  | 7, 2 => 0x3d1d5acd69ac86440f99cd2671b991112b31984be5d2d334b2572a949425127931ea1b25
  | 7, 3 => 0x9cc4cca7a4e490a0959ecf2170b999a6652107cee75399cce261371941d386f954d8de56
  | 7, 4 => 0xa1996372a3f1d511219fd0a434190c32131a2b27281259c83ccb3c9faa1171893cfa52d6
  | 7, 5 => 0x99a566b3936cd8f40f07cba6731a083e51488fb68f4509151e4546192d81f453a8d0eb44
  | 7, 6 => 0x34a2ea088a353e9d2f99980806591cc29a95a58e4f54c9999694d6a5cb64f3f93528df49
  | 7, 7 => 0xaa41c1f53a3998f552a8d321a39079a64b4d5b4de343937d0d820f07aa26c6599c86870d
  | 7, 8 => 0x3d49655569c532b127abb5aa31b9bcf09e656c50680391cce6363432186ad19aac96321d
  | 7, 9 => 0x94514b527a3cceb0a8ae43a675b44488df1fad0d0c31434cd61f44858e46e3999c464959
  | 7, 10 => 0x9bd2e0f09974bec34c90d286960194fc1f3aafc32b0529757a315d8c2543b189e495512f
  | 7, 11 => 0x3a996cc96b2c8263198691e8f26b203e973a4ad8ca14dac22c721b60cb667629cd321695
  | 7, 12 => 0xd91068503acf27d148f93e350ab4d067f40860e4d332a6440f559b29953968445666767
  | 7, 13 => 0xa7c32dab69003e670ea183e160f4ac862634b644ed76a23c6cca8a374acf5588643a3056
  | 7, 14 => 0x54578da6f6c49e3572b8af8b26907c423a0fafcdee1471a4312b2e5f568f518a35bedd09
  | 7, 15 => 0x7dd6974d07c341e39941417275a19d64d1a991eab76aac4ca3665b95364d74b9b06bc6d
  | 7, 16 => 0x3f14299789503e2318544f273409e43a374c1a195732fa450e0e0f99ddd2b29b703e6b76
  | 7, 17 => 0x90ddd7d2432d457237bc8e6274c079816cd630c941f33a743217319b8d0cb474e1e93531
  | 7, 18 => 0x894b81f7b97876f437ab4869a645f525110b1a25616342b4a24b4e391986850951b5733f
  | 7, 19 => 0x79eac75b4aa02980fa04defb3f1cc6e6c7a3d1ea5f4c2d438657c07ce8733792c957d1b
  | 7, 20 => 0x1b8d12a3286e0264399d56473764a8dca13789dfe49371bd117c65a60cefd3a3d1ea6450
  | 7, 21 => 0xbfc8a325299144c3450da70f4654ac24dabe34dc9173993a2ca30e8d1d4a084c0c217d39
  | 7, 22 => 0x85dee5f3737cba5d1f861be78651a2da72be3d45082958dcc65cd8bce0e1b0a93e0a490a
  | 7, 23 => 0x282fa5f0d929960f0b45c9489099bc6a6e95a9140fc6534cf29695bac30074ca1958695f
  | 7, 24 => 0x98c1ee1321a576366507b59b14107d64ca9c8dd481e0f34cc8f52da1ca97265222006e37
  | 7, 25 => 0x7cbd2b725f140b680b2516651432ccf050ac2140693f9383e0f254d4e52a654e35a1a65
  | 7, 26 => 0x99c86b04bc355a1d066b50e4b376b1be860fa5430f51c90a01ad858ad30723483cce7866
  | 7, 27 => 0xb7c6698659b9bccb11a6d36276e32cf4a51a3d1a41f7488d64730d86d4af40f4a9cb0f52
  | 7, 28 => 0xbf9425d302d4c92a50a49ea9839b2c6cae65861963695368e6c0b9a64a173473d2546925
  | 7, 29 => 0x83c32650d32cb8ca518dce09f406b52f131b458c8c10ec4222573a3d14a357a079d4cc65
  | 7, 30 => 0x9e4def78532d72333932c86431d1a1068669849d4692f3ac54697ac51424b3fa3d7a193c
  | 7, 31 => 0x8dc42a83997d627b0d924ce374d27c76a47a95626543483146876bbbcfcdf305f4f1ad07
  | 7, 32 => 0xa39961c7e3e22cf6653d0e66560bfc6c69248762e2558b79423637accbe4b3e36c96c386
  | 7, 33 => 0x6b0d072d69b0d2b075c0c36f9391bce68a8bacc292a37404f2213f1a03d03658d83e6f0b
  | 7, 34 => 0x9b45e372a8757cf4d65cc965179239430b30079ba3b2ea6dfd3939284966f11ac0d27f58
  | 7, 35 => 0x5f5b67a393a994894c3d03e787a9cc9c1e7a079c8a114b594b192c9a1ea348ba194a6522
  | 7, 36 => 0x90ceadd3c86221011b07e34de5792c4d251b99e2cac95988dea260a24ba5f2732cc01f0b
  | 7, 37 => 0x2d2721f8b078ddac7a6b256413107a56152eb2cb9114c3f49501119bd62e51a4ad30074b
  | 7, 38 => 0x9210407335f4367d068ecbeb33992e1a968bc863e337432d071d4586d2e1525858e6491b
  | 7, 39 => 0xa8cfe1b2e994526265a7c8642954fcde1a6fa5cc0ca0fb52f8df683d0e6c73a9a4461517
  | 7, 40 => 0x92cfe72881a196ad0b08d2e1591b4c34f51393dfac86d54604b4379ed32851b37d32190c
  | 7, 41 => 0xac494731ba5534c91bbfca26272aea54f5253358d39259203e9b0e60c36875892a2cca95
  | 7, 42 => 0xc6cde660f86d412a39a643e478e8a4fe171407cbacf281c94299694ac29dc9c932e5390c
  | 7, 43 => 0x99d325d3d07ca939075cd0d7252ae03eb7079b4964f3f965229b4b870e6654d450d2111f
  | 7, 44 => 0xbbc866b4c8cce8695b979caa519a58772232a68d23131b063a35893791d114237c721121
  | 7, 45 => 0xbc9e8caa827d3724698383cd2be4a95cdf256b5601e7a4e112a3591ccee8778a84dc837d
  | 7, 46 => 0x99cc6297db948675126b64ec60f9e2da50603d1965f0ea1d0d38b990cab1b1b3d486730b
  | 7, 47 => 0x1a12f281b8c194ca47859ea7f4732ae67f378351e310c1a438a10d994601e802b14864bf
  | 7, 48 => 0x9d4367f0d9900dac8b3d4865a9534cad17431a41e9b469350e657b91c32731f880e61834
  | 7, 49 => 0x5ccda379736b19b12e999e8a332a6e4a980fbbe30dd56a1db6208892ce72d393d6569928
  | 7, 50 => 0xe411a1904f45ab7c6a7975
  | 8, 0 => 0xd0e7f419f5f55b38391ce74739e32e6f3a95cb6712b314ae6f3599cb6601e0f286610196
  | 8, 1 => 0xcc2fa4a95d30e74359cb5321b9fd265f380f078e687a5cf6874927cf68f479607a57459b
  | 8, 2 => 0x9267b33a107e773e391ce7473a5d4e9349a2cb66f51a65466f43a7d12728e958465f3197
  | 8, 3 => 0x7e5f5199cc25751a88514267a0cbe9f459628697469507e7f4b1bcf6957d9ece9a47295
  | 8, 4 => 0xd2e9744504ae84ca0f93e5b2c95ab256aba4d3e812b9cd46741f453d67c7295aaa5731a4
  | 8, 5 => 0x1ca56499f1ce8742954ae692b961c83f377f4ae733999852557d25cc556aa393d5541f9a
  | 8, 6 => 0xd16792a651a68b4198cfe7c1f59d4cc74695d368f4f9b4a8d3479d1ca56987a98e9b419f
  | 8, 7 => 0xcd51d6d55d066f2d9eab567400fd26901f985f03f47a9cb6a12ba4a1a572d9d1ce6f4f9f
  | 8, 8 => 0x842d8cba61ce7f339acfe8e11a5bf8e667a24aea32fa8d30e52b9fd18e64f96cfe974c65
  | 8, 9 => 0xd4e941f451ce7aff96bf8e63796459eb3da4cfe8b41a0d3e992b9c1ce6b2e95aa8e6ab9a
  | 8, 10 => 0xcb6701f9c9383f53a1cbe94cba51ce6b359bce4952b24cc0d331a9cf03f2f96cb6a2ffa4
  | 8, 11 => 0xcb69e674c1ca574596cb69a8e394ae5b3f599294101a75b03f3999bfc23437fd083f52be
  | 8, 12 => 0x8546f3e39d2e6b37a3d4678739dce4234da6d083f3a8bd06733a50cd03c727ad4a57539d
  | 8, 13 => 0xaae7749a6d019468becf67b3f5507e6a1a95d446f5199cce5f3fa51a6a12a0fd00e473a1
  | 8, 14 => 0x3d2a331a74aa0287a9ce66741a3cf684739bd1e5f2f9fcedfe6327cc5fe6639d3e7eab9e
  | 8, 15 => 0x1ca54729507e681e3928490cb7fd267d2ba8d25312a65aaea6ffa7cb66f519a1ce9e8f96
  | 8, 16 => 0xd0694699ccb65b300f4aea539a23d69f4f08bf9432d47cfc374b974a9eb3f9607d56b3a4
  | 8, 17 => 0xd36974c50cb4ccd2be2866b33a932e6f3e39d3256119f856852b98
  | 9, 0 => 0x5f2f8a0be281412abe5f2f8a050282f92a39281417cbe5f2541ebe5f2f872504a83ca050
  | 9, 1 => 0x39
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_55 roots_55 9 s ws hint
  | 1 => checkCutEntry dom_61 roots_61 9 s ws hint
  | 2 => checkCutEntry dom_62 roots_62 8 s ws hint
  | 3 => checkCutEntry dom_23 roots_23 7 s ws hint
  | 4 => checkCutEntry dom_59 roots_59 8 s ws hint
  | 5 => checkCutEntry dom_57 roots_57 7 s ws hint
  | 6 => checkCutEntry dom_19 roots_19 4 s ws hint
  | 7 => checkCutEntry dom_51 roots_51 5 s ws hint
  | 8 => checkCutEntry dom_58 roots_58 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_19 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5_16 : ∀ i, 16 ≤ i → i < 28 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 28 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_208 : ∀ i, 208 ≤ i → i < 221 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 208 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 221 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split z6_112 (range_split z6_128 z6_144)) (range_split (range_split z6_160 z6_176) (range_split z6_192 z6_208))))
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
private theorem z7_288 : ∀ i, 288 ≤ i → i < 297 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 288 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 297 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 (range_split z7_192 z7_208))) (range_split (range_split z7_224 z7_240) (range_split z7_256 (range_split z7_272 z7_288)))))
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
private theorem z8_96 : ∀ i, 96 ≤ i → i < 102 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 96 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 102 → Z 8 i = true := (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96)))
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

def target (x : Fin 6 → Bool) : Bool := (17411197641431384321 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [9]⟩, ⟨.or, [8, 0]⟩, ⟨.not, [11]⟩, ⟨.and, [2, 11]⟩, ⟨.or, [10, 13]⟩, ⟨.or, [12, 4]⟩, ⟨.and, [14, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_128573__k11_aux

theorem PEqualNP.Outside.V_meta_128573__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17411197641431384321 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17411197641431384321 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128573__k11_aux.upper, PEqualNP.Outside.V_meta_128573__k11_aux.lower⟩
