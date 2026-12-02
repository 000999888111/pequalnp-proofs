import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128756__k11_aux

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

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0x55cccccc55cccccc55cccccc55cccccc55cccccc55cccccc55cccccc55cccccc
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0x55f050f055f050f055f050f055f050f055f050f055f050f055f050f055f050f0
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_45 : Nat := 0x333300003333
def goal_45 : Nat := 0xaafaaafa50f050f0aafaaafa50f050f0aafaaafa50f050f0aafaaafa50f050f0
def roots_45 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_57 : Nat := 0x303030303030303
def goal_57 : Nat := 0xaaaaaaaa55000000aaaaaaaa55000000aaaaaaaa55000000aaaaaaaa55000000
def roots_57 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0xccccccffcccccc00ccccccffcccccc00ccccccffcccccc00ccccccffcccccc
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xf000f0fff0f0f000f000f0fff0f0f000f000f0fff0f0f000f000f0fff0f0f0
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x55fcdcfc55fcdcfc55fcdcfc55fcdcfc55fcdcfc55fcdcfc55fcdcfc55fcdcfc
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xeefeeefedcfcdcfceefeeefedcfcdcfceefeeefedcfcdcfceefeeefedcfcdcfc
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xaaeeeeee55ccccccaaeeeeee55ccccccaaeeeeee55ccccccaaeeeeee55cccccc
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xaafaaafa55f050f0aafaaafa55f050f0aafaaafa55f050f0aafaaafa55f050f0
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xfcccfcfffcfcfc00fcccfcfffcfcfc00fcccfcfffcfcfc00fcccfcfffcfcfc
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xaafeeefe55fcdcfcaafeeefe55fcdcfcaafeeefe55fcdcfcaafeeefe55fcdcfc
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_27
def pairsG : List (Nat × Nat) := [(0, 2), (1, 3), (8, 10), (8, 24), (9, 11), (27, 11), (16, 18), (16, 24), (17, 19), (27, 19), (25, 24), (27, 26)]
def r1sG : List Nat := [0, 1, 8, 8, 9, 27, 16, 16, 17, 27, 25, 27]
def r2sG : List Nat := [2, 3, 10, 24, 11, 11, 18, 24, 19, 19, 24, 26]
def mpG : Nat := 0xfff
def pool6G : List Nat := [29803231183362]
def xsM : List Nat := roots_27.map (· &&& dom_27)
def goalM : Nat := goal_27 &&& dom_27
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa43d7899
  | 4, 0 => 0x9d277db1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0000f000f00f000000c0c0c0ca0a0a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x8c84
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
  | 0, 0 => 0xfe0e3ce20a20f32
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc8cbcc88b77332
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

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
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

namespace S_29
def pairsG : List (Nat × Nat) := [(0, 4), (1, 5), (13, 5), (8, 12), (8, 24), (13, 12), (16, 20), (16, 24), (17, 21), (29, 21), (25, 24), (29, 28)]
def r1sG : List Nat := [0, 1, 13, 8, 8, 13, 16, 16, 17, 29, 25, 29]
def r2sG : List Nat := [4, 5, 5, 12, 24, 12, 20, 24, 21, 21, 24, 28]
def mpG : Nat := 0xfff
def pool6G : List Nat := [32010878059524]
def xsM : List Nat := roots_29.map (· &&& dom_29)
def goalM : Nat := goal_29 &&& dom_29
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x86580566
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc00033003300c0c0c0c22222222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 30 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc0e3ca24f26
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfd0cb8b6f306
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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
  scr dom_29 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_29 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_29 roots_29 goal_29 5 := by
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

theorem low_29 : Lower dom_29 roots_29 goal_29 5 := S_29.noCircuit

namespace S_45
def pairsG : List (Nat × Nat) := [(0, 4), (1, 5), (1, 33), (13, 5), (8, 12), (9, 41), (13, 12), (44, 12), (13, 45), (32, 33), (32, 36), (44, 36), (40, 41), (44, 45)]
def r1sG : List Nat := [0, 1, 1, 13, 8, 9, 13, 44, 13, 32, 32, 44, 40, 44]
def r2sG : List Nat := [4, 5, 33, 5, 12, 41, 12, 12, 45, 33, 36, 36, 41, 45]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [14349704102916]
def xsM : List Nat := roots_45.map (· &&& dom_45)
def goalM : Nat := goal_45 &&& dom_45
def NN : Nat → Nat
  | 4 => 5
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xdad9bb2f90d2d75080b37b3d7fefc1c26d6501a2
  | 5, 0 => 0x90d2d750
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0000000c00003300000033c0c00000c0c000000003333cccc000000033000000330088880000888830300000303
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x77946a9474e454c46884
  | 5, 0, 0 => 0x6a94
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 46 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xa720607a72017ffa039f805b9637
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x8740e0fb76c0dbfc931f0ccb9224
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_45 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_45 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_45 == dom_45) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_45 goalM u ys) : RunD dom_45 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_45 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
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
  scr dom_45 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_45 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_45 roots_45 goal_45 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_45 goal_45 := by
    have h0 : isConstB dom_45 goal_45 = false := by decide +kernel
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

end S_45

theorem low_45 : Lower dom_45 roots_45 goal_45 6 := S_45.noCircuit

namespace S_57
def pairsG : List (Nat × Nat) := [(1, 33), (8, 24), (9, 41), (16, 24), (17, 49), (25, 24), (56, 24), (25, 57), (32, 33), (40, 41), (48, 49), (56, 57)]
def r1sG : List Nat := [1, 8, 9, 16, 17, 25, 56, 25, 32, 40, 48, 56]
def r2sG : List Nat := [33, 24, 41, 24, 49, 24, 24, 57, 33, 41, 49, 57]
def mpG : Nat := 0xfff
def pool6G : List Nat := [27595585886232]
def xsM : List Nat := roots_57.map (· &&& dom_57)
def goalM : Nat := goal_57 &&& dom_57
def NN : Nat → Nat
  | 3 => 5
  | 4 => 6
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x758279d55e0451ec12796d59106cad9700f0ae40
  | 4, 0 => 0xbc812ecca7f82d975e0451ec4b3af45d3c254b2d3aad8827
  | 5, 0 => 0x4b3af45d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c00000c0c03030300030303c000c000c0000030000000300000000000000c0c0c0f03030303000000c0c0c0c0000000202020202020202
  | 0, 1 => 0x40404040404040703030303000300c0c00000c0c000300030003000300
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x10631403150340332103
  | 4, 0, 0 => 0x198b4184040140319804a190418074
  | 5, 0, 0 => 0x19804
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0x30771fae08e00bffe0f400b5
  | 0, 1 => 0xf4afe6cf8ae6
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x305715aee8ea06affff95f95
  | 0, 1 => 0x6afffcfaaee
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_57 == dom_57) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_57 goalM u ys) : RunD dom_57 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_57 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 5 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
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

def isoMv_58 : List (Nat × Nat) := [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_58 : Lower dom_58 roots_58 goal_58 5 :=
  lower_iso isoMv_58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27

def isoMv_60 : List (Nat × Nat) := [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_60 : Lower dom_60 roots_60 goal_60 5 :=
  lower_iso isoMv_60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29

namespace S_31
def pairsG : List (Nat × Nat) := [(0, 2), (0, 4), (1, 3), (1, 5), (13, 5), (8, 10), (8, 12), (8, 24), (9, 11), (27, 11), (13, 12), (13, 15), (31, 15), (16, 18), (16, 20), (16, 24), (17, 19), (17, 21), (27, 19), (29, 21), (31, 23), (25, 24), (27, 26), (29, 28), (31, 30)]
def r1sG : List Nat := [0, 0, 1, 1, 13, 8, 8, 8, 9, 27, 13, 13, 31, 16, 16, 16, 17, 17, 27, 29, 31, 25, 27, 29, 31]
def r2sG : List Nat := [2, 4, 3, 5, 5, 10, 12, 24, 11, 11, 12, 15, 15, 18, 20, 24, 19, 21, 19, 21, 23, 24, 26, 28, 30]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [34218524672514]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 17
  | 5 => 63
  | 6 => 25
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf03c40fae90e96b5e67083b8e1286c87c1eda44bc0c8f565b5b68f55816b521a7957157e751aba454057757933b00850313927612bc9de2229546f931f292a7e0fc3e1b6
  | 5, 0 => 0xf2b12500f2765820eea19148ec3cacacea902df2e42ed18de05b7550dc94bc9bd8f0e129ce52c4facd39c9f0ccb50bf0cc3f0898c2e94eaeb5b68f55b4467528b41bdfa3afa8c772a9e72701a4f5db36a27efa479d0fb1089a9a42799a158479989ce8d797c79bce922f5a4b906efd6490641777887f5fa97f95d58879238a6e727850c46c6f13c16612c5fe65ba88e36491cfe8618213e05e2e0e305da950305a54699b5838009955cfe074526e3f6d5193853b4f67311049137d18433f09704290eeb933337731320ec84b2f9e77af27b9bfe1273501e126fc623b2515df972338967d20f514d61cc7a99914e17f6b0e0ae49e0db1f25705cd3a89
  | 6, 0 => 0xea902df2e39fa026d5d7a2ceceef2316b98e8086b762f0afb41bdfa3aacb8ff0a78f08149a98d019974979bd92b4184b922f5a4b8fd54a8762f72036599be9b234b0cb8f2c35619126fc623b258c480e1f16380d14e17f6b0d59fc0a09e2bbbd090d6eb4
  | 7, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfff0f0f033333333fff00000f0f0f0f0ff000000faf0faf0ccccccccaa00aa00
  | 0, 1 => 0xffffffffaa000055ff55ffaa88aa88ff00aa00aaaa0000fcfcfcfcffff0000
  | 0, 2 => 0xffff00ffaaaaaaaa00ff00ffff00ff000f0f0f0faaaaaa00ffccccccffcc0000
  | 0, 3 => 0xffffccccff00f0000000ff00ffccffccaaa0aaa00000ffff0303030355555555
  | 0, 4 => 0xeeeeeeeeaaaaa0a0ffffaaaaffffff0055005500aaffaaffffaaffaafff0fff0
  | 0, 5 => 0xfffff0f0fafafafa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x44310040c405242111004404040410100f40c4040438404040c404d40c404c42c404a41c304040c9040420704040c4006414404040c20404
  | 4, 0, 1 => 0xc10134
  | 5, 0, 0 => 0x2141016d575040565414101595410158f5509056695411619a550404069540c405652015935548501599520b10159540c405852141016157101595521424101485040065
  | 5, 0, 1 => 0x214081595f214256521e1015948241595550405675480c404055030564d481161955204040555150311650c4056014850404d5211504594850404c52140584d5c0c40565
  | 5, 0, 2 => 0x21c101015410159a5204062555410161a51d40c159540c9056520750159540c45865503101014884404052201010148504040515410159485090585214118194405655a5
  | 5, 0, 3 => 0xe50405650c405655540564da52140810148101595521410189481016155214101996550404a5903101594851619352140404d48504063521410149400c40404
  | 6, 0, 0 => 0x8509056521424405660085045865008504040521410158a621410159a600850159352141015806214a0405660140c4056521c504056600850405650085040585214127056622150405662205040566
  | 6, 0, 1 => 0x810159557c850405662140c4056621410159569485040566214101598601410159a59085040566a485040566
  | 7, 0, 0 => 0x85040565
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfe0f082afb7fff82401981c10fe09007f07c42a82401fc1f10
  | 0, 1 => 0x1f6ffffc480007c1dffc1f10fe0f887fc4803b83c21fff200
  | 0, 2 => 0xfff907ffc7c7007c01ffc1ff033f1f7ffc7c43f82401fc1200
  | 0, 3 => 0xfff9007f07840001be1fc1ff0fe0f8800037fc47c3de00e0e3
  | 0, 4 => 0xff8f8e7fc7843fffe39fffff00000707fffc7ffe3ff9fc1ff0
  | 0, 5 => 0x3fffc21ff1f1c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfd6e6d2ab136bf581019a5c5af040406697d6aaa764a001b00
  | 0, 1 => 0xfbfbfffe0203ffc9fe151b04f04dc007c0003befeffffe080
  | 0, 2 => 0xfff04f87c6c703ec03fe09fe032d1d287c6c03eb774bf5a080
  | 0, 3 => 0xfffdd2f827300003ec1f5bfe50d0d8c0007dfc410101e0e4e3
  | 0, 4 => 0xaf9d9e87c6063fff739ffffe0f0427007dec7fff3ff9fadffa
  | 0, 5 => 0x3fff9b59f5f5e
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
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
  | 5 => 17
  | 6 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf28583b0d33acc35ce8987c6bf55ea1aaf086ff49a98d01992b4184b8f9570a77f482aa17a23c09a5f84236f599be9b252b9fb64472e25f72ca649641f16380d0e36b057
  | 6, 0 => 0xe269044ac3e14ac69dcd98c67f5dffb9569c8b90564c935621a8620b202fbf561e29e5df
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xc81010000100000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x104049400
  | 6, 0 => 0x10150
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_29 roots_29 5 s ws hint
  | 1 => checkCutEntry dom_27 roots_27 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 17 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 17 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_48 : ∀ i, 48 ≤ i → i < 63 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 63 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 25 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 25 → Z 6 i = true := (range_split z6_0 z6_16)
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

theorem low_47 : Lower dom_47 roots_47 goal_47 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc0000cccc, 0, 2)] (by decide +kernel) (by decide +kernel) low_45

namespace S_59
def pairsG : List (Nat × Nat) := [(0, 2), (1, 3), (1, 33), (8, 10), (8, 24), (9, 11), (9, 41), (27, 11), (16, 18), (16, 24), (17, 19), (17, 49), (27, 19), (25, 24), (56, 24), (25, 57), (27, 26), (58, 26), (27, 59), (32, 33), (32, 34), (40, 41), (40, 42), (58, 42), (48, 49), (48, 50), (58, 50), (56, 57), (58, 59)]
def r1sG : List Nat := [0, 1, 1, 8, 8, 9, 9, 27, 16, 16, 17, 17, 27, 25, 56, 25, 27, 58, 27, 32, 32, 40, 40, 58, 48, 48, 58, 56, 58]
def r2sG : List Nat := [2, 3, 33, 10, 24, 11, 41, 11, 18, 24, 19, 49, 19, 24, 24, 57, 26, 26, 59, 33, 34, 41, 42, 42, 49, 50, 50, 57, 59]
def mpG : Nat := 0x1fffffff
def pool6G : List Nat := [29803231183362]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 4 => 8
  | 5 => 20
  | 6 => 9
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xa0d097ae5af655b252d80a742e4a4c0f2db3810a2c5125521c798bc01353efc8
  | 5, 0 => 0xde9de427bae8afdf9277612a730a82926dce66bb6cbf7b03670c46a45e51666f5cfaedf45bfda66c569e100052d80a744d78740844c40fa43cee81e5322136462f47939721c98ad11af15dc10f4a3ef8
  | 6, 0 => 0xdf9b2baf9374a8b29113e543771306257407ca1a6ecbae43104786800e05193208a582c6
  | 7, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0a0a0a00000000a0a0a0a0a0a0a0af0c0c0c0f0c0c0cf0000000f000000f0f0f0f00000000c0c0c0c0c0c0c0c50505050505050500f0f0f000f0f0f
  | 0, 1 => 0xf0f00000f000000f000f000f000f00f0f00000f0f0000f000f0f0f000f0ff0f0f0f0f0f0000a0a0a0a0a0a000000000000f0f0f0f003030300030303
  | 0, 2 => 0xf0f0f0f0a0a0a0af0f0f000f0f0f00f0a0a0a0f0a0a0af0f000f0f0f000f00f000f000f000f0000f0f00000f0f0000f0000000f00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x194c041904a4188c04208294190c84390464194814188204
  | 5, 0, 0 => 0x10464a0e8411946234a2a3988d251b4ae32806521906d290ca0188c041b44602b8468a546e2082a3708d056b8414a8dee11946d608cab190465
  | 5, 0, 1 => 0x190468a8c823016c3208ca3a90465
  | 6, 0, 0 => 0x6d708d16b0dae119803688d251b5c41198756b8466035c23255636b846600064119003690465
  | 7, 0, 0 => 0x36b8465
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xe4120000016f39b90fe101c87f080ffd2000521c4203ff486323780f7f
  | 0, 1 => 0xfc3f840739fc3e3f0fff01cfff0fffffffc00016f20000b7ffe3780f7f
  | 0, 2 => 0x7ffff39bfcffff1c87fce6fcfffc38c603c1c0f000fe0600078
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc96442264b2739bdafef77807e210ffe44225b5c56acda6c6327f81def
  | 0, 1 => 0xf83f508639f8be3e0ffe218ffe2fffffffaa64b27110006ef761280844
  | 0, 2 => 0x7ff2739bfcffff192ffef6f8fff8b9c60741c1f001de0e000e8
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 29 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 29 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 23 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 23 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 23 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 23 then wireAt i else 0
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
  | 4 => 8
  | 5 => 19
  | 6 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x9f8556466bb3eb195bfda66c5219cfe348d0de4026e0f9d71b2e4a580e051932
  | 5, 0 => 0xa86a6d81a3a89baf88ac94387925c81c628e3a565bf39d3a5ab265045552ce9849ce25c8453b747b42ceb56b3da41c433c58dadb31a80ded1c2b91e01604312b0f0260ba0c7175bf03876782
  | 6, 0 => 0xa967b50989a9dbc07a230fa4638b81de5bafac8c4638bc0343cbfcf33d5622630f0260ba0d6ebd47
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x120400000000100028400000210000320408000000000000008008410000210404488420084008802100e200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x22433210
  | 5, 0 => 0xb4344a4ba7344987645
  | 6, 0 => 0x6a6665a666
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_57 roots_57 6 s ws hint
  | 1 => checkCutEntry dom_58 roots_58 5 s ws hint
  | 2 => checkCutEntry dom_27 roots_27 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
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
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 20 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 20 → Z 5 i = true := (range_split z5_0 z5_16)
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

namespace S_61
def pairsG : List (Nat × Nat) := [(0, 4), (1, 5), (1, 33), (13, 5), (8, 12), (8, 24), (9, 41), (13, 12), (44, 12), (13, 45), (16, 20), (16, 24), (17, 21), (17, 49), (29, 21), (25, 24), (56, 24), (25, 57), (29, 28), (60, 28), (29, 61), (32, 33), (32, 36), (44, 36), (40, 41), (44, 45), (48, 49), (48, 52), (60, 52), (56, 57), (60, 61)]
def r1sG : List Nat := [0, 1, 1, 13, 8, 8, 9, 13, 44, 13, 16, 16, 17, 17, 29, 25, 56, 25, 29, 60, 29, 32, 32, 44, 40, 44, 48, 48, 60, 56, 60]
def r2sG : List Nat := [4, 5, 33, 5, 12, 24, 41, 12, 12, 45, 20, 24, 21, 49, 21, 24, 24, 57, 28, 28, 61, 33, 36, 36, 41, 45, 49, 52, 52, 57, 61]
def mpG : Nat := 0x7fffffff
def pool6G : List Nat := [32010878059524]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 4 => 2
  | 5 => 9
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x82a3e901300cbcd1
  | 5, 0 => 0xf6b9c127c4ec6a0dbb40cffc90a0db9c5836e843532abcb747b36e1143e2c35c142ecbba
  | 6, 0 => 0xe8865fd0782e51cd487a5a2b30ead9672f8f29321944d73e
  | 7, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc8888cccc8888033003300330033cc00cc00cc008803030303030303030cccccccc00000003330323033303230cc00cc00cc00cc02222222222222222
  | 0, 1 => 0xcccccccccccc888b333003333330033cc00cc00cc000000000000000003333cccccccccccc0001111111111111111cccc0000cccc0000000000033333333
  | 0, 2 => 0xcc88cc88cc88cc8b333333322222222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x194804188204
  | 5, 0, 0 => 0x90914851b82402bc6120146e200ca30b48051848062ac612295240190a3390065
  | 6, 0, 0 => 0x1a42401980909008500ce12014034900651a621201a03484806
  | 7, 0, 0 => 0x3484805
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf83ffd9c3180f01f9cfe1e4529c4388ffd20201ca7f0f239cfe1fc0016f2ce
  | 0, 1 => 0xffffff9df1fff01f9cfe080000002fffffffa01ffa434c7e0ffe000016feff
  | 0, 2 => 0x39cff9ff7ffff3ce
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe7ffcdc7381d03f18fc5305adc579bffe44489ef7f7fef18fc5f86732724e
  | 0, 1 => 0xfffffcddf3fff0bf18fc5300000019bfffffcc8633636c7e0ffe10000dddbb
  | 0, 2 => 0x339ffdff7ff2724e
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 31 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 31 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 18 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 18 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 18 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 18 then wireAt i else 0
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
  | 5 => 17
  | 6 => 20
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xc705c985aeea3562a02101d594da21818b84ec7a6a00ee96681f6d33653667d861c1332d52f7ffa047275ab2456c2c50444174141af66afe120450360874101405d65b6e
  | 6, 0 => 0xe335c3d3d46c9046cc9e836fc50133acc2be4c71c2a4578bb479dde1a323d1d69c6afba4938a29818cff9f0a788d02856921a5eb6888f6dc66c80b75653667d8433ec291390efd9126460bbe1acbddc7
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x61000e1020000300000021000a10202102000018d10000002
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x79988746551243210
  | 6, 0 => 0x66666727060000660066
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_57 roots_57 6 s ws hint
  | 1 => checkCutEntry dom_29 roots_29 5 s ws hint
  | 2 => checkCutEntry dom_45 roots_45 6 s ws hint
  | 3 => checkCutEntry dom_60 roots_60 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_61 == dom_61) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 9 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 6 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 0 = true)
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
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 8 := by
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

theorem low_61 : Lower dom_61 roots_61 goal_61 8 := S_61.noCircuit

def isoMv_62 : List (Nat × Nat) := [(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]
theorem low_62 : Lower dom_62 roots_62 goal_62 8 :=
  lower_iso isoMv_62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 2), (0, 4), (1, 3), (1, 5), (1, 33), (13, 5), (8, 10), (8, 12), (8, 24), (9, 11), (9, 41), (27, 11), (13, 12), (44, 12), (13, 15), (13, 45), (31, 15), (16, 18), (16, 20), (16, 24), (17, 19), (17, 21), (17, 49), (27, 19), (29, 21), (31, 23), (25, 24), (56, 24), (25, 57), (27, 26), (58, 26), (27, 59), (29, 28), (60, 28), (29, 61), (31, 30), (62, 30), (31, 63), (32, 33), (32, 34), (32, 36), (44, 36), (40, 41), (40, 42), (58, 42), (44, 45), (44, 46), (62, 46), (48, 49), (48, 50), (48, 52), (58, 50), (60, 52), (62, 54), (56, 57), (58, 59), (60, 61), (62, 63)]
def r1sG : List Nat := [0, 0, 1, 1, 1, 13, 8, 8, 8, 9, 9, 27, 13, 44, 13, 13, 31, 16, 16, 16, 17, 17, 17, 27, 29, 31, 25, 56, 25, 27, 58, 27, 29, 60, 29, 31, 62, 31, 32, 32, 32, 44, 40, 40, 58, 44, 44, 62, 48, 48, 48, 58, 60, 62, 56, 58, 60, 62]
def r2sG : List Nat := [2, 4, 3, 5, 33, 5, 10, 12, 24, 11, 41, 11, 12, 12, 15, 45, 15, 18, 20, 24, 19, 21, 49, 19, 21, 23, 24, 24, 57, 26, 26, 59, 28, 28, 61, 30, 30, 63, 33, 34, 36, 36, 41, 42, 42, 45, 46, 46, 49, 50, 52, 50, 52, 54, 57, 59, 61, 63]
def mpG : Nat := 0x3ffffffffffffff
def pool6G : List Nat := [34218524672514]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 1
  | 5 => 6
  | 6 => 472
  | 7 => 986
  | 8 => 283
  | 9 => 22
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x7fdf3f80
  | 5, 0 => 0xb60b07c2a4a48c638acc4db56214cb5e4a0b38a547e10309
  | 6, 0 => 0x1bab65551b09fffd1afba9e41a6fab5a191d323818e40606182be3b616df3ce71618a86e1516332714add6911480ffbb146e894813ecf13913a7e0c11396586d12a8906c123931b211b571cf1125c5fe111ee2ff1100321e10f67c0110ee150910cab90210aac5be10416c161022ddbf0fc7e1e40f2d43ff0efd143c0e33c7b90e077a7c0da2053a0d9f1de60d5babb30c7981ea0b92d3d90b92080c0b26eacb0b0d22f20a3edfed0a1e31510a01214809e5a46a09b104fc0922416a087a858d07a39d16075ad88d0748621a0558271f054c2c58053f3f980517acfc044abe790383827b036cdc5b03450eee024712d802305aa501e4a70e013248aa0004ac72
  | 6, 1 => 0x32fc7e7c32eafe2c32a284ca3230fe13322895b2320422643174c860313c1fa4312e9bb2310e9c75304efedd2f19cddd2ed0b4412e97a0a12e55452c2e24c0572ddba9162daaeabe2d71d71e2d22f79c2d138f542d0df3342d0b40992c9ff64a2c581c8e2c2c52cd2bedc5d12bb305f62a8d3c732a29588929edf23e298c2afd2955e05728ce70c72791efa1276f68442706d6562669979d2651c098251f730825181e6d24727454237498d922732fee2265fcdd2264ed6f223cdded21ea6daa20e6da0320c24674202215df1fe205301fdec7f51fde28751f0d45eb1eea2a391e1c2d021e0b9a8c1db7f4151db2c1681d989ce61d19e9a11caf4a5c1be6d6b5
  | 6, 2 => 0x4bdf236a4ba890b54b97aa414b76c6d44a82c732494fc6964931c4c848abd3154804bf8f47d8ca3647ab0a85479893a04792a730470d49cd46bea31b46b1c1b8461f7aaa45bf225c45b45a7b44511919439b78cd4366d76e428c883442410deb4160c317413ecd4440903154401ebbc63fda6fd23f533b5d3e86536b3dc299f73d6089e83d01d3cb3c5d803f3c4b6e9c3c151c9b3be6efd13be09d3f3b3a508c3a2c1a4639bddf0e39bbd92539784cf438f62a6038528371383ef5c937f46bb037b7d278375c6514374712233728eb4737276702368d7fbe36369b913617435735eba021352b559b3503844134d8372634c6be6334b9a369337cb72f3347b365
  | 6, 3 => 0x68938c71683af68c67b29c49672da8f8668cd2c6666f22796640782b65ecc41b65dc31a564b6682263acb755632cf015631e845a626814c1620c928b620a0d1461a531946161d80c608d9b965f97610a5e24a7425de93f875d78b3585cba394b5c7c911d5b92744d5ab50d465aa924fb5a7d5a6b599395ba5956b60158fc9e5258b5dffd58a3698a585e921957fe583a57f8662e5738c8965726a7165702894455e6998a55a88e4555816a5a552376a7545ba0d7541de1e2540cc15553f7bced53e1bf8a5366d485535e51e552e9505f52ddba0b52cdc40e5214e84051b24439519011264ffc86634e8eef6e4e61ac294e302a1e4d5361564d1ff2134c093cc1
  | 6, 4 => 0x8718785285fe4e51857d4861857158b9848722f6841c5199830ae7a581fcb15f81e51e2281a9fb37817f4afb813f29da806352428030200a802672897fc502c97f5b88137ef7fe1b7ea0efb37db2d3037d8e36897d8764d97d7b26307d52f84b7d4606b77cf92a927cd063437c6ac5da7c11c9137b98ce3b7b7902c07b3832d679f92ccb79cd3ffc78e4a4c8785fcdae785b0b17784c3d1077b7cb43762a2c5f76173374755d33d6754f43ae754b75e274297a2b739549a7734d04a072afe01472721bef7201c1f971e222c7714c526c70fd72ea70e86e82706869f56f7fbda26f6286ba6ea8488b6e619e266daed7776d9b8b716d2cee786bc520cd68f9ee56
  | 6, 5 => 0xa74d1bfba7076b63a6c30677a62b449ba545f5a9a5288388a3b416aaa3548f93a2c29491a203d315a09cfc84a019fb329f5fb15e9f4997679f26ab569ebf81e39d24fef49d13f6189a7e4feb9a36ce5999a36235996f14ab9958866898d17e8198789285972b06f096053d6d95ed34d695710ce995315aae9474301b944ddf319419aea4932815ae92eab27192c431c492a330509293960392247bbe91de2237916b90179112a1ce90beabe490840bcd9016d5a68fd556a88f0696cb8ecbc10a8ec156718cd57d848c88f5dc8b65e5a48ad5b1988a16b9ce89f5a0118951de7a894f5ca5893ca7da88f3d6cd889a837a88808739885a70208826dd53881c3b6d
  | 6, 6 => 0xde2de343ddacc143dc715342db64790dda19d691d864895bd7999e19d77c86cfd7494b7bd62ff44cd5869773d4de3547d4a6149dd39344e5d31165f2d2595127d0869a15d070eebfcea3888dcdbbce3fcd2f9a87cd150e54cbd93675cadd1da7caa0abfeca7a46cac9ed10d9c8da2ea5c800b723c7f6f96fc786c63dc743236cc72c1f2cc6497b17c60655a9c5238f64c43dcd90c3aee65fc38d2f93c35e8c85c1fa7d18c089db99c0454128c03ed133bf666da2bf641216beb6f92bbae96b2cba04a7adb9e25cb3b7c9b9bab7c4d9e3b7277feeb69f1060b64ff35db512430cb297d2c0b194ccd3b04c36d4ac3cf8f8ac146625ab6f876eaa9195a4a89118d0
  | 6, 7 => 0xff4e5314fe8f7aa7fe681ddffe4d1684fda2b7ccfc05b8baf83f9a69f64a9f11f524d58ef3b3a410f2720bf4f2073a97ef0537bbee2c696eee2b2cacee1b0908ea05bfe9e59ff4bce54bb223e4ef62dce47777d2e418b282e33a2cacdf33b3ea
  | 7, 0 => 0xa3edfed0a36433509e616a0097f4255096ac2cc08eb11d108e7c17a08c04d1d088ec9d5086df8bb084cb7f8082cefe80812e9d207f760fd07e435f007c7e41907bfab4607b8934507a09209074686bf06e09c4206d1977a06d133fa06be7c2e06a471e506a21a960682030e06533b140644efc8063e36ac0635bd6e0632a5a50620bd3c05fa45d505b2eac505ab6a7705a5de470573298d056af0ba0558271f05197825050cdc2204f6fead04dab4f0043d33b903fe10b503d7f99c0359d33603392633032ffe1802c57eb202850993022c1911020a349501c7bd4b01be086c015f4010012ae199012a4ec100cb0f8c009978f500528583001c45a10004ac72
  | 7, 1 => 0x140640e7138d4ee71357233a133bd655131d41d912d17d7312a9817012a8906c128628ed126785641229b7271227f09d11a8ad8e1183b7ed1182c6e9111fd40310ee9665108dfb001082e40b106ea5fa105cb296105936d40ffae5910fcf05c80f8a923d0f7d0cdf0f7c4e400f5e8c8c0f4f24830f250b2c0eeac9300ed51c0e0ed4b88e0eabbbcd0e5684bd0e25de390e17fd410de050250dd6cf3b0dd55dce0db0d3410daeef0b0da37dfd0da2053a0d5babb30d55eedc0d52e72d0d4e55230d1a20270d152e4a0cfdf2310cec1ba70c9d39c50c9328990c6465da0c4eb6810c3025590c2d1daa0c1b94cd0bd38b9f0b9db11b0b7770420aa50bd80a9cd305
  | 7, 2 => 0x1fd284831f9a60091f2b4afe1ed3372d1e0b9a8c1df5c4f81df4cffb1de93ccb1dd645d51dc7c5df1dc4ed111daa88951da1c6791d815c911d64beba1d3526381ca711891ca1fc5c1c5f3cfa1bf4b44a1ba123781b8f8cf31b5aa7ce1b57338b1b47721f1b249c4c1ad3b1b61ac720e31a985c9c1a81704b19763e0f19729319196c97d419587814190eaf2f18e0f11418b26e221892709818917f94187a62a6181b6ec817e67a9117e17fa4178494c717803e9d173ca74e1728e5cc16e3f63b168f70151674e95d1673e5761656f99b16031c4915e3d4b915c01824159e41e515907a511586e4e0154ef37814d5f8e814bee2c5149a4ea1148ebdcd144ddb3d
  | 7, 3 => 0x2cbfb75d2c4e51f92c3fd6182c2419fa2c002f4b2b7e36a02b641f9a2b2189222ad1ccd52ad101ba2aa184d62a81d2442a6a8d172a20277c2959a0af292ec3ba292d555f290c466228acf73c28acc3f328788e1827e176d327d6091727b43dd427af0de92791efa127872db92769357d273c4f3c26de0b2926bbad5026199f9726144d3626099ed525ea529125d9f48e25b6ee0d256512812515830824f3d6142466b75c23efb98523da46b823b0b50723a5bdb723a4806d23941853234cf81e23450ca4231e048e23176e0b22a79c8f22272e9b21da66e82181d30c21701c6821536014213b8299211def2220cb0c8a20786fbf202d96911ff900b01fe20530
  | 7, 4 => 0x3b9622c53b901f663b3a508c3add98ba3abbc6d33a9deb413a8e31643a57ddc139f7320a39f5ae2a39bb472c397e7fb937b7d2783743571136d0589a36c90eb036c62f0a3666efa43622fc1e35ca33573583222d358231293564cd0835277ccd350e8d433501728f34b0ddda34676613343baa9e3403b3df33d25804338c9ad2338b145733536a973344fbd3333fecef32d4864e32ac8e8132a284ca318e383a31581182313e03ad3119d491311656bb30a94148306caa7b306461c7303adb3b303247ff2fb2927d2fa60ebd2f16dd022ed106232e5969022e1f778a2e1d68462dca65fb2db947482d7eac952d4ca52a2d48cd4d2d22f79c2d0b08af2cc6b4a2
  | 7, 5 => 0x4828eedb4819470e4807b8db47ed9aea47d9b37e478a6e5d473a6d9246e9b5e346e2ca6946dacf1f46346683462698db4623f110461814c645cc75a245bd00e64591ff1b4508bbf344c58ca544c5818044a55afe448f2a7c447f5f9c44462f21442d00d1441edf1f43ff470e43f9671443f8662a43f5429443dc1dad43db2003438e2b93437f917b437e409f4341a9c542f9159c42e4851042e11d4e4270e0004208476141588a44411b3e6b40e6327b40d095c440a1669c4038f65a3fe1dd833faa646c3efae0763eecfcd43ee6314f3de6e0fa3dc651123dbce0d53d71fd593d6e98473d5edcee3d4d45463cc117773c7bdb083c5d338d3c30dda73b985839
  | 7, 6 => 0x51901126513e13e550f4e59f50ca3539506f73195067d0f35059102e5047705c4ffb3acc4fb750c94f968dac4f94cfd04f75793c4f5a6fd74f2fba634f22f2e64f09552f4ebdb7684e8eef6e4e7a72fa4e318c0d4d7b070d4d28be384d19e5974ce710f94cd4e6414cc3be474cc021bd4ca85c534ca0b7c64c7de44c4c7d48184c2263b34c1de4d44c068e574c0423914bfbeabe4bf51ad84be15cf54be144934b5abdb94b59e9114afc9a304aee95694acd49174abb17904ab651bf4aacdde34a8e4a264a4d8f334a2a9dec4a07ce474a058ddf49ad9e844991664849700ee1495678b6494f19304910e1cf4906e25f4904d46948f220d54887d501486b9cc5
  | 7, 7 => 0x5dfc82eb5d97f1e35d05a0265ceb5e295ce708675cb318ee5cab1d725caae01b5c8704475c7c04cf5c4b330c5bf026f65bde49cb5bc475985bb9c0fe5b8d4f6b5aca5d735a79a54a599395ba5919f9a458ec85ee58e0007b58c7185158bd7e3858612ef15842b2e65822534a58039e4a578a7e975778fdd0570a8d8356f51c3656d3c25556ac910056abf8c1569e151f5693bce8567c9fe4562ee551559b095255784b9c552c42cc549316a95478803b5477e0bf5431b23f542a9fec541f4d9a540cc15553dac537536d4d2653561912533d603a5302965c52e9b53252adb8d25281bc6d5271f78f521aaf22520b52db52084b2c51cea8ce51ccfdab51bb968e
  | 7, 8 => 0x6e25ed676e0b83d76df9a8166d72199c6d3e70846d043ea96ce5ba546cd730016c9f13a56c96dad26c873f416c81d66a6c6b07056b7aa4ea6b77d9276af00c856acf03966a3a5f1d6a161b4269d06f0569cae70769c4a3f969bc6b2669a94191698f8f7768c40f0e689eda7668025c1d675d008e668217dd65df9c0165b5e2c8655c4e5a651f355d6506604864b69d8264a6aa8e6493563e641d01ce63e1f7df63d37bfe63c6203c6390d3ff6318093862bc2e5c62adb27b628562b1627d29de62626a1b618f8ef7617b5421616c99a260f8d64660222eeb60050ef15ffed7895fe36ae45f4dc09b5ebdbb665e51b1f95e447c8f5e2d20ca5e2b0c335e053f7f
  | 7, 9 => 0x7cf813e67cc9b9387c85f1297bd8a2127ba3efb57b483cc37b1dd25f79cd3ffc7993c5dc796e7aac7941415e78d0df78788ff4d67887bc037879d861786dfc5978225a4c77540ede76f54e9076e6e14376dea870767a2845765f42f57645b546762971fb75c117c075b9f7257589de61758859847563c628754f25c8753745407480d24773e5a4f873964a8973944620737e297e730b5b4672c7a5f272ba3b1172b1197d72a6417172a089e971faf0d171c312f17162f4397162bd4570fd72ea70e8ab9670cd5ae470827fab707dcbb8707653cd7036c48e6fc2e2136fc1dd5d6f987e2f6f8f69a76f72cbd06f508a4a6f309df76eec8df16eb4585a6e97e31f
  | 7, 10 => 0x8f6a7ab58f4ddcde8f1133548ee001eb8ec5f6a58e902fad8e6302838da3c9108cd8809b8c7b7f7b8c3afb688ba0673b8b55b5f88ad5b1988a7a9db88a0f033c89a6aaae88d4431e888486d18856635b8808c2b587e29fff87772c7f874f8de986d960d486cd349d8662f071860c2be6857df6d88569583985220220849fcae683d33bbc839ce2a78394a9d48352a486834bc1578304972582f72c4482f711c782b2a860829f101482771924826d74338232e66481f9b0d781e71ca881a30f91818e7667816d22cc8147aab080e3c6c680df133980c6784c80c510097f6227847f5b88137f1a8fd67e98b6e07e62c7897e2fc5837e2a12b67dabbaac7d197eef
  | 7, 11 => 0xa13deac6a0ba2447a09cfc84a08d943ca0855b69a07d0caea019fb329fc856e19f9e1ee29f67cab99f25690c9f0c24059dfb72369daa7bcd9d8e14769d3d8b049d2f0f239d185a189cf995a19c6d66999c0945a09b5bb1f19b53791e9a67f3379a43ff869a030f40993a663299357d91992334dd990cd0489836ef2697fd6b5a974d88409728c2da96d0132196793360965c95899652eef895f0bde495ed34d69559c767954be00e94b7a81294a57d5a947f040f9458a6189419aea49366975a93593a8c9350940a934ff48a92db4d9f92a41e0692646ea3921287d091cafb8a919631ea917d698591248d7d9103db5190f1fd3290880b659073a6618fb5f930
  | 7, 12 => 0xb53b688ab46771ebb4603763b4122ae2b3c24a54b371f52cb34fb490b34c3be7b341a868b30ab7f0b2cbd61bb28f99edb1e34f28b1a60c98b194ccd3b0ecb274b0c74a2eafb7d47aafb77c2baf98b4e8af5aa227af25680daf0603d3aeba08ffae7a07f8add95b2cada61f2ead81abe0ad66c568ad5c62cbad09eef0acb391a9ac40fbe5ac2a5629ab6e7098aa25f412a96fccbea927f774a8d0e661a89118d0a85af744a7d5a60aa7c8dcf2a7b3f797a78974f5a76b4f4da7352dc1a6d0c780a6768364a62086d1a54714f0a4b1ae6aa4a067c7a42fd810a33be304a30a0e8da307e057a2e7f739a2a0d34ba228926ea1dfedcaa1dbf7f7a1c22db6a1687ced
  | 7, 13 => 0xd71e836ad6e1ca6dd6d45f23d5f72ec6d5a576d8d50993dfd4d7f2d4d3d9ab78d35e178cd28c41a5d25270bad10ff778d0656311d01426abcd8463cacd3ae17acd0d9aa2cc5e9a47cc30f993cb9c5832cb349801cb19a1c9ca7074eec9f3d846c9e39e8ac89f3d84c89e0ee1c786c63dc75cace6c722d832c6af14d6c6278cbcc599a974c47ed87dc360deafc35653b2c33155b1c29fa425c1959e42bfd73578bf0ad265be4929dbbe12bb2ebdfa0914bde508e2bd266794bbdea910bb9c4542bb7b7f1abb047345ba506113b950c380b93a9098b8b4c543b89f0619b7c8f818b7ae802ab75e26bbb69d3206b684ef73b63f02efb63ab781b6355c70b5df9bc7
  | 7, 14 => 0xf54a0a26f4d2a7daf4b303e2f3dd572af2eb2fbaf21c2967f1bbfcddf1a8a6dff17526c4f1249f18f100029ef0d999e6f0592944f04df3e5ef335fc1ef12d323ee2d6990edf34286ed115675ed105b43eb9c5f34eb30572eeb2fc48eeaf0aabeeae36aa4ea0ad032e9cae13be9a43147e8e53c0fe8d36004e8655acae80a535ee6eba6c8e6e489dbe6d3c175e66c2523e6343ff9e6341ff9e62b425de61c5f1fe6029dcae5e1b3ece5465ba0e4a63fcce47777d2e2d452cfe1ecabf5e1e47322e0addcd6e010dfbadf96d62fded39494dec9210cde9849e3dc0b2512dbb5b57bdb491d5bda7c2b47d9749860d966c903d8af5abbd79706b6d7899138d74112a8
  | 7, 15 => 0xffc9fb9dfea4321afd676c26fcc6eb4efcb0afc1fbc1bc8dfb98a968fb50f6a5fb428c45fb157fd0faf13167fabde7d5fa926c17f95bfe2df93ac6c2f9294428f82aba96f8037aa5f7a500cdf7813a1af74232a6f6d76149f6c05a35f671312cf5d8cd65f576b647
  | 8, 0 => 0x24f1d90e24c639ab24c4815c24ba3ed62331811321f40ce0214b27412085ba6f1eb180c41d3ebfa81d0c61251ce606691c1a73291c1160c61c0b1db81c02e4e51ae55435196939d2180f157b1723715416ed244d14e281d514b7efae141f8fdd140ddc3213b478a212b5374511b6e00f1106cdc710dfc44d10af5719108a262d10739a890ecd7e060e9187990de1f81f0d4c5b2b0cd4669f0cc27f900c9500f20af1fed60a9f6c030a6e47250a4a180909d69a710970372307f908f707f0d02406d33f7406533b14058c8cb804be9b5d0451cc9a0402104d03edab4903e572760327c54502c7e1c6025a06d302183851020fff7e01dd076b01c0cf2f00f26ece
  | 8, 1 => 0x49dfd61948bfad1f48a30f4847e5621746cd9c5044aae86243cfd02243cb072843a4cbbe41e4c453414c634940fe68b240f62fdf408d44063fd89f2f3de6e0fa3d9f9c853d41059b3cc117773c79d3023bcc4b8e3aef4c653a9cdd1a3a2919be3913ae5c36fa74a836aa157735e35c6635db2393352b3a5934f9221f34bd92e333dbc03533c0c90033ac494933513a603284d74d327c9e7a3265f79931c32ec331740dfc315f0dca30b17a1b30a9414830452eee2f164a2a2dc35a212dbb214e2d2b64b72c9d909e2c8995d12b42fd002ad82ba329ac83962944441728a5bcb427d93e0026ebfa1426dddbc726c74c06268e2ccc25e00859259565192547379b
  | 8, 2 => 0x8374ea79836cb1a683490ab0824f20f6824ebd768128f3f3810644fc80d5b09b8077f719801c3ae37db0481d7d601b887d57e2b57c3a52057a98c0657a076bf279fc07f679cd3ffc7742741f773a3b4c76b73a4776374ac7752fd48170227bd66f36b6b86ebc912d6ea16f056e04382c6d6ed5cb6c96dad26b3d020a6afb3f026952e2d9684ad96a6608c41365962e4f64ede01564d6e24c63e033f762740fe8621b7fc560f5b64260c081b7608a602b5f6ce3e65ebd6c475e471a635c5f40f75b1760205a9a33625a0f56b158bcfd23555e780a53fb90b353ebb6ee537f76e651a2f1b551529dc4509f8ca34d2e4be94cae6cf64c8d80f44bba97004afa3168
  | 8, 3 => 0xd6494dafd5f72ec6cff609b7cf584eb3cddc3d11cd0d9aa2cb78c448caf302b8cad8ea57c8a647b4c634e73dc58557c3c52d073fc4cca2acc2d474bfc2157f87c1959e42bf9c689bbf942fc8be769f18bb5f66ffba63bacbb9a45e1db981579cb806c79fb800f691b7f96484b6c414e4b6b375dab25ec8e9b160e5e2b158ad0fb03b1c5fafd73875af0a244eae08364cad7136f2a99d0106a888922ba77db8c7a42a80b8a4234630a32c9765a32013a5a304b735a156df12a08ce91fa04f7c21a039bc459f57d0349f574e1a9e9b8e0a9de491ff9c26fc249b0132a1979476b890dec3a290c13cd38c27a78488c8f86086bb2776861b4d8585b3ccb184689b4d
  | 8, 4 => 0xff1a6c23ff123350fdf4a2a0fabb6945f9294428f8efc2edf8037aa5f6c5c63ff61649e1f28c5bebf1dccc71ece046c1ec4ae460ec01c0ebebf3dd49ebeba476eace13c6e9a376e3e6f82e66e50d18f3e3a3bb46e27df1c3e010dfbadb7c6105d830a26ad8286997d70ad8e7
  | 9, 0 => 0xf92dd199f61649e1eab44034d43a869fc02871deb749d50ab160e5e2b158ad0fb03b1c5fa423463090600b518f8b65ae77cbd18269904ec95d017f513ef2c9303e51fe3b3ba45360358f846f242a74e017a485a0167ebc1d
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f050f050f0fcfcfcfcfcfcfcfcccffccffccffccff00000000ffffffffffffffff00000000ff000000ff000000ccfcccfcdcfcdcfcaaaaaaaaaaaaaaaa
  | 0, 1 => 0x555555555555555500ffffff00ffffffff330033ff330033f0f0f0f0f0f0f0f0ff0000ffff0000ff0f0f0f0f0f0f0f0f0303030303030303cccccccccccccccc
  | 0, 2 => 0xffff0000fffffffcfffcfffcfffcfe00fe00fe00fe00ffff00ffffff00ff00ff00ff00ff00ffffff0000ffff000000ff00fa00ff00faff00ff00ff00ff00
  | 0, 3 => 0xfff0f0f0fff0f0f0ffff0055ffff0055ffffffaa00000000fff00000fff000003333333333333333fff0fff0fef0fef0ffffff00ffffaa00ff00ff00f000f000
  | 0, 4 => 0xfafafa00fafafa000000fff00000fff0fffc0000fffc0000aaaaaaaaaa00aa000000ffff0000ff00ffaaffaa00000000ffeeffee00000000ffccffccffccffcc
  | 0, 5 => 0xff00f000ff00f0ffff0033ffff0033fff0faf0fff0faf00000ff000000ff00fffcccccfffcccccfa00fa00fa00fa00ffff000fffff000fccddccddccddccdd
  | 0, 6 => 0xffff0000ff000000aaaaaaaaaaffaaff5555555555505550ffffccccffffcccc00ff0fff00ff0fff000f000f030f030fffff0000fff00000ff00ff00ff00fc00
  | 0, 7 => 0xff00aa00ff00aa00ff000000ff0000ffccccccffccccccffcc0000ffcc0000ff00f000ff00f000ffff0000ffff0055ff00ff00ff000000ff00aa00ff00aa00
  | 0, 8 => 0xfff0fff0fff0faf0ff00fa00ff00fa000033003300330033ffffff00ffffff00fff0fff0faf0faf0fff0fff0fff0fff0aaffaaffaaffaafffffcfaf8fffcfaf8
  | 0, 9 => 0xff00ff0fff00ff0ffff0fff0fcf0fcf0fac8fac8fac8fac8fffafafa000000000000fffc0000fffc00000000ffaaffaaffffffff00ff00fffffffa00fffffa00
  | 0, 10 => 0xff00ff00fc00fc005555555555555050ff00ff00ff00f000ff00ff00aa00aa00fff0fff0fff0f0f0aaaaaaaaaa88aa88ffff0005ffff0005ffff00ffff000000
  | 0, 11 => 0xffff0000aaaa0000ff00ff00ff00aa0000fa00fa00fa00faffee0000ffee0000ff00ff00ff00ff555555555555005500000f0f0f000f0f0ffffafffa00000000
  | 0, 12 => 0xaaaaaaaaaaaaa0a0ffffffff00550055ff00fc00ff00fc00ffaa00aaffaa00aaffff0000ffaa0000ffffffff00110011000000ff000000fffffffafa00000000
  | 0, 13 => 0xccccccffccccccff00000000ffeeffee00ff00ff00aa00aaaaaaaaaaaaa0a0a00000ffff00ffffffff00ff00fa00fa0000ee00ee00ee00eeaaaaaaaaaaa0aaa0
  | 0, 14 => 0xff550055ff550055fffcfffcfaf8faf800ff00ff00f000f0ff0f000fff0f000f00ff00fc00ff00fc0000fffa0000fffafffa0000fffa0000ff00ff05ff00ff05
  | 0, 15 => 0xfff000f0fff000f0ff00ff00ee00ee00ffaa0000ffaa0000ffffccffffffccffffff00ffffff00f0ff00ff03ff00ff030000ffaa0000ffaaff00ff00ff00ee00
  | 1, 0 => 0xff05ff00ff05ff00ff03ff00ff03ffffff00ffffff00aa0000ffcc0000ffccffff0003ffff0003ffff0000ffff0033cccfcccfcccfcccf00ff00ff00ff00aa
  | 1, 1 => 0xfff0fef0fff0fef0ffccffcceecceecc0000ffff0000ffaa00ff00ff55ff55ffff00ff00ff55ff55aaaaaaaaaaafaaaf000f000f000f000f000f000f050f050f
  | 1, 2 => 0xfffff0f0fffff0f0ffffff00aaaaaa000000ffee0000ffee0055ffff0055ffffffff0000ffff00ff00000f0f00000f0ffffcfffcfffcfcfcaaaaaaaaaa00a000
  | 1, 3 => 0xaaaaaaaaaaaaaa00ffffffff0000050500ff00ff00ff55ff00ffffff0000ff00ff00ff00ff00fa00ffff00ffffff00ccfffcfffcfefcfefc000fffff000fffff
  | 1, 4 => 0xcccccfcfcccccfcfffccffccaa88aa8800f0fff000f0fff0ccccccccddddddddfeccfeccfeccfeccffffffff000000555555555555555500000f000f000f0f0f
  | 1, 5 => 0xfffafafafffafafaffffaaaaffffaaaa000000000000ffffffffffffffffff00ffaaffaaffaaffaafffffffff0f0f0f00101010101010101fffff0fffffff0ff
  | 1, 6 => 0xffffffff0000ff00ffaaaaaaffaaaaaafffffff0fffffff0f0f0fff0f0f0fff00055005500550055ffffffffffaaaaaaffffffffff00ff00f0f0f0f0f5f5f5f5
  | 1, 7 => 0xfffffffffff0f0f0fffffffffffff0f0ffaaffaaeeaaeeaaf0fff0fff0fff0ffffffffffaaaaaaaafffffffffcfcfcfcfffffffffa00fa00ccccccccccffccff
  | 1, 8 => 0xffaaffaaffaa0000ffffffffccccccccfffffffffffffcfcfffffffffefefefe0000fafa0000fafaffffffffffffcccc00000303000003030000550000005500
  | 1, 9 => 0xfafafafafafafafafffff0f0aaaaa0a0ffcceeccffcceecc11111111111111110000000033333333ffffffffff00f000ffffaaffffffaaffeeffeeffeeffeeff
  | 1, 10 => 0xeeeeeeeeeeeeeeeeffffffffffff0000fffafffafffafffafffffcfcfffffcfcffffffffffccffccffffffffffeeffeefffffffff0fff0ffffffffffffaaffaa
  | 1, 11 => 0xfff0fff0aaa0aaa0ee00ee00ee00ee00fffffffffff0fff0ffffffffffffffaaffffffffffffaaaa00ff00ff00fffffffffffffffffcfffc00000000000000ff
  | 1, 12 => 0xffffff0505050505050505ffffffffaaffaaff00ff00ff00cc00cc0000000055555555fefefefefefefefe0000555500005555aabbaabbaabbaabb
  | 1, 13 => 0xfffffffffafafafaffffeeeeffffeeeeffffffffffff00ff0000000000ff00ffffff0000f0f00000000000000f0f0f0fffffffaaffffffaa00ff00ff00ff0000
  | 1, 14 => 0xfffffafafffffafafffffffffffafffaf0ff0000f0ff0000fcfffcfffcfffcff0000000005050505ffffffffff000000ff00ff00ff00cc00fffffffffffffff0
  | 1, 15 => 0xccccccccccccffff00000000000f000fffffff00ffffcc000003000300030003aaffaaaaaaffaaaa0000000000003333ffff000000ff00000055555500555555
  | 2, 0 => 0xf0f3f0f3f0f3f0f3fffffefefffffefeffff0000ffcc000011001100110011000000000000005555ffccffccffcc00000000000000330033ccccffccccccffcc
  | 2, 1 => 0xfffff0f0ff00f000ffeeffeeffeeffeef0f0f0fff0f0f0ffaaaaffaaaaaaffaaaaaaaaaaaaaafffffafffafffafffaff0000003300000033ffffffccffffffcc
  | 2, 2 => 0xffff0000aaaa00000f0000000f000000000f0000000f000000000f000f00aaaaaaffaaaaaaff0000000011111111f0f0f0f0f0f0ffffaaafaaafaaafaaaf
  | 2, 3 => 0xf0fff0f0f0fff0f0f0f0f0f0f0fff0fffffffffcfffffffc0000000000000f0fffffffffeeeeeeeeffffffffffffffccffaafaaaffaafaaafffffffffffffafa
  | 2, 4 => 0xffffffffff00aa00aaaaafafaaaaafafffccfcccffccfcccfff0aaa0fff0aaa000000000005500550000000055005500ffccf0c0ffccf0c0ff00ff55ff00ff55
  | 2, 5 => 0xffffffffffffeeeeffff0000ffff5555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x180802004
  | 5, 0, 0 => 0x60d0601400a0b06020000450182c100005280c04050002540602040000ea020301400045
  | 6, 0, 0 => 0x184018081208d84022010301000610880040c040018241f080200004601878200c0006d83a1206020001360187018000d84d806120d0401000601864040c0400180602040001213601860180800039806080002426176018482c150400180614030201e1360184818080004580610060201e0e6
  | 6, 0, 1 => 0x183010001785d8062e0803010006018b420080005d806120f8200013601840100f050b18242b08030000460184820060283d806020301400136018483e2a04001806290803010006018482006140018060602800261760a088200c04001806021383010006080301000130118062508018100f6
  | 6, 0, 2 => 0x180818080784d8063a0803010006018e4700c040018060c0400026266018dc18080784d80612080206c0a601848200c040d58241f1104010006018d02410030918061f0102000336018482008000c98040c0006c26046018c418080004d8060206020002f60600036130b811806121803010006
  | 6, 0, 3 => 0x18d024060784d824220602082136090ec18000d81182008000281c046018488010040018061406020003f6018501000050f98061f0e040100f6090f42000050118061206000362f6018485a100006d878220803010006108f0200c040018760c040002e0461a048200607811806121583000136
  | 6, 0, 4 => 0x1920040c040018061223840100060000c160c04001406122303010006018081805001158880204000140460187c200204091806120b0ec10006018487a000504d8061221840100060910854080001180620010300a006018503e080004d8062b0e040180f60180818050403d806100400014236
  | 6, 0, 5 => 0x1940200c04001806140603c36136018489e0c040018061227040100f6018089a0c040018061c08018100f608030100f1601182810030200004626040040c040018061003020004b6018401808120b180608000281c136090400c08001298921208030102460187820080002983e10010201e046
  | 6, 0, 6 => 0x18d0241007825806420c02000176018400c081205d80614030200013601020000a098118063708018102460190ca802040018061229820001360f8ec04080001180602030300a0060400014130b8118061001030105260184018082905d8063708030105260187c04080784d806510803010006
  | 6, 0, 7 => 0x9000360a09811806122d8301000601848200c041698061408000360a60904010002c8118280c040007c046080080c08078118b01c08030100060195c040c0400180629080181000608018100f0b8118061208030105660190830020400180610010181024601830100f098b1806122115410006
  | 6, 0, 8 => 0x18401000050b18c010010301000601808180807985806141e84018006018483e46040018061223978100063004018080005d8240c0400066046018f4a802060018065f2f0301000601848600604001806421d82000176018483e3b0403d8061221060001b6018481808209758065c08020000a6
  | 6, 0, 9 => 0x18401e1b0505d806121d830106762607c2002040018180800038260460f04018080001180612210ec001b60e0301000098118cc120803010006018481000099658246506020000460199018080004d80602030201e1360198ca80c04001806060403c2617631048200c040018243d0600026046
  | 6, 0, 10 => 0x18e41808000b1806140403c14136018483e10041b1806121d818100f6018401808079ad8200206020004a601848846a040018200c040002e4a601850040c0403d8061206020826960184818083404d8240800024260460e910040c0400180614080200009601840040f0d8298060c0400026236
  | 6, 0, 11 => 0x903010001781180610010201e096018f0a80c040018242d080200004601840100f0485d8241006000364a601848e00c040018061208018de006018483e54040018240602800260460f088200c040018241006020006e6018081808001b580614080180a006018f4300206001806122301810006
  | 6, 0, 12 => 0x1850700c04001806123b04010006018081808001d58067408030100060187c042a0400183a121c03010006018481808001cd806100602000726080301000160118e210060200004601850200c0403d806122781810006018081808079158061c080301e1b62e040180800011828100600036046
  | 6, 0, 13 => 0x2e088200c040018425c080301000608008180f0d811806570101810006018a4200c0006d8200c0786c2e046018d028060004d806122102000336018400c08001e5806123c0301000601840040c1206d8065c06020001360184018240d85d8067708030100060185018000d84d8063708030481b6
  | 6, 0, 14 => 0x19f0241003001806530e04010006091940c08000118280c0403c2604601860040c0403d87a10010001404601848aa0c0403d806140602048136019ec18080004d8e222080301000601910160c0400180612211941000601908382a040018060c04000262c601848f40c04001806141d83010006
  | 6, 0, 15 => 0x18481808002018063708000360a601918040c040018067f08030100060191818080005d840020400014046090401000051298063d01000141360190c200204001806430802000176019f8040c040018063703020001363e84018080012980602030a810006018480a000484d8cc120801810006
  | 6, 1, 0 => 0x1840040812029806120602000866019f02810030018061004090141760185010000504d8063708020480a60184818082904d8068508030100060193c040c0400180610040001484601a0c200c04001806820803010006018488c0c0006d8061208019020060184886100006d828100400014046
  | 6, 1, 1 => 0x800810002c811806140803010006018480c08001cd8200604000580460184820240d8298062e08020000a601848200800221824060403c260460184818080021d80637080200009608008100f050118061227830001b6080201e0a0b811878100400014046018480c081204d824421d82000046
  | 6, 1, 2 => 0x1848bc0c040018061f2300810006018400406028018060206020008c601a2c040c040018061208030108a6018400c050005d806121e84018246018485a4604001806122a830106760184018000d9e58fa1003020000463004818080004d8063c040001413601848540800225824100786c14046
  | 6, 1, 3 => 0x1910040c0409180610060201e23601848200812025806100006c142c608030100f0701183810060201e04633040040c040018060204000265963304018080005d8061006020480e6018401808002358061c0803010246018181000098b18243d080301e04601848f4060400187a020600026046
  | 6, 1, 4 => 0x14840180800011806121d820005960182c180800185806120b194100060a030100009811806370600036136220081808078118060215030001b601848760c042418cc1e080301000633048200c0006d80612478401000608030100042011824100403c1204601a38040c040018240c04000264a6
  | 6, 1, 5 => 0x1a4c200c040018060c040902617601834180800115806370602048136018702008002498061004000122c6170401808000118241f040002604612840180800011806140f84010006018801a0c040018060c0400026846018492210040018061f2a00810006018dc760c04001806122115c10006
  | 6, 1, 6 => 0x4b8702008000118240c0786c260460193820020400180612060903613601a58040c040018062506020001360193820080005d806120302000866018401808002558040c0403c26046060201e130b8118061004000140e61e03010000981180683080181000601840100005251806020602048136
  | 6, 1, 7 => 0x1830001b098b180637040001413601830100009a61806122f0181000601a6818080004d806970e02000136018493210040018fa100600036046331f4200c040018243b060201e04601850200604001806122984010006019500406040018200c0006c5804601848760c040918200c0400130046
  | 6, 1, 8 => 0x90201e0a09811844100602000946018481808002758b01001030100060184810240504d8b010060200017601830100009a518061006020009c6018080a080002980612060200033601849360c040018063b06020002c60913c1808000118061003020002660184886080004d806020400014136
  | 6, 1, 9 => 0x1978040c040018065401030001b60197818080005d8063d080081824601820000a098b1806141e830001360184820080028180003010180a005018dc200c0427d83a1001030100063e8401000050118062503020001364f048200c0400183a10060200017601850001b0504d806930801810006
  | 6, 1, 10 => 0x10008180807811806121d820008960187c38080004d80631080301068601808100005185806122f030001b60185010000484d8060d0803010006018d028100300180612080194800601809460c04001806120f820003361e840040c0781194412080301000601850200c0006d806120803010a16
  | 6, 1, 11 => 0x18700c080004d87810060201e0460198c2008000298061005830100060907c200807811806120302000336018501808000bd8b07d080301000601850040800029806100602000a56018482005000258062b0e03000136018ec0408001658061403014001360a040180807811806100600036266
  | 6, 1, 12 => 0x1800360a0985d8067f0602000136019501808000398061c2a03010006018482006538018061203020002f6019f024060004d806121e9501800601848bc080002980634090001213601a98040c040018066a01030100060185020080002980602040001445601950040800029806122702000136
  | 6, 1, 13 => 0x184818000d8cd8065f1d83010006019f028060004d8066306020001360184018080012d8068506020001360183010001985d806020006c14136
  | 7, 0, 0 => 0x1abc3e100102000e0308008180504001c0644558081808003aa8061001030100f7018d024100300026e03080300a080005dc06ae08030100056bab0064401030100075500c200c0403c2ee03558401808001e5c061255840100004baa8063c080301000701848200c0400152e03090400c0820801c06a809030100009b8000610060201e0e6
  | 7, 0, 1 => 0x1880200c0403c2ee035b040040800029c06b50904018000db8482008000282e04701841680c0400058e0001910040c0403d8064409030100f09b800241f08020000465500c24550602000e030803010005985dd6403080081808003ac40634090400c0070184820b00602000e00018401808002118000309040100f04b00d5c121d83010007
  | 7, 0, 2 => 0x1848200c0409026e031e040180800115c064408030100016380c401001030100f70185024100302000eab0803010000b811c241001020000a023ae40612080301000701848200c5c02000e000184018081205d8060c040002617163800061406020001365b80c200c040002ee00018dc200c040918061f08008180807b80c20020602000b37
  | 7, 0, 3 => 0xc52100602000c1203030100009811d760301030100009b800200c0403c2e0460185020060602000e001e04018080001180612298401808003aec060c04000261770184820390400014eaa01848200c0786dd74031a048200600380d2e12060200033701848200c0403c58eab08008180800011c244211040180800380006100103010246
  | 7, 0, 4 => 0x184018080005d86e034b048200c04001d840309030100009b80c24100302000c170184004bc0602000e0309040180800301c061e08030100059bafc0612080301000701908200c0006c2eebe0184018080005dc061208030001b59b80d2e123283010007018497a100602000e03082f018080005dc001001030100f023048200c0403c26047
  | 7, 0, 5 => 0x184804080002826e030931c200c04001d8c0308020000a0bbb14061208018100070184820150302000e125584018000d811c06ab3e840100005380c841c08030100f70000c24100609036c0309020000a0985dd8803090400c08003800062e08030100060000c241f0400026c0321040040c0006dd7c0308008180800399824ab0803010007
  | 7, 0, 6 => 0xc780c0400026c0009040180f0d8118061006020001765b80c3e1001020001376500c24100602000e035405018080004dc06ab01030100009baec0612060003613701b24280c0400026e030903190080004dd8c03080081000053ab0061208030100f701850200c0006c26e03090301000098bdc061208030100f49380d560c0400026177
  | 7, 0, 7 => 0x18499a100602000eab11040040c04001d5c1208020000a023af8061208030001b75880c3e100102000e0309040a80604001d62035580818080038000602060201e1360184820bc0600036eab1104018080005dc06122f830100009b80c241004001980a701840040c0400196eb101aac18080005dc0003060201e130bb2c406375583010007
  | 7, 0, 8 => 0x1a5c24100602048eb124848200c04001c06120803010002cbb4406120602000137018582006040002ee03092ac18000d84dc061001018180807b848381006020000476800cfa100602000e60090419e0c04001d620309030100f09b80c200c04000262c75d80c243b0602000e030801818080785dc061421030100009b80d9c120803010007
  | 7, 0, 9 => 0x4b848200c0403c08e03090ec180800249da6031b840180800380cfa1006020001376800c24100400014eb101849560c0006dc0003090301e1b09b00c52420803010007018482008000295aeaa0184884080004dda403090401808003ac4061006020002c701848200c0400046e03090419e0800225c0616080080c0800380c68120803000457
  | 7, 0, 10 => 0x184818050403c26e030803010000b985c06d50e04018080039240612040001413701b5024650602000eb1019f4200c04001c06ae09020000a09b80c38100602000897018483e101d82000e0312908200c04001c0612558ec1808003800061006000362c66980c20020602000e00018dc200800029824ab1104018000dbb4c06100602000177
  | 7, 0, 11 => 0x5b040040c0400008ed6018401808000b1c06120803010006d380c200604000261770000c24430802000cd901848200c04001c069709030100017b80c24100602000d870187824100602000e0308008180800185c06100635c100016380c2420060140013701848380c0400026e0001848760c0403d9ac0309030100f09b80c88121c83010007
  | 7, 0, 12 => 0x1849be100602000e12210400c0800011d6e03080301000163ac4061001018100070184018de040002eedd0184818080004dd62030801810000bb80d2e12060201e13701840040c0410400edc01848200c04001d62031b8400c08003b6c065f08030100070004844100302000c030803010410005dc061001018100009b80006122303010006
  | 7, 0, 13 => 0x1849780c0403c26e03090400a0800029c067d08030100059b80c24100302000e170184820380302000e0309040180870001c06100133c18000dbae8061003020001770184820cf0602082e030833c18000d85dd2e121d830100002380c2410060003661701a5c200c0400058e0309040300604001d7e030907c200800380c20020637810007
  | 7, 0, 14 => 0x184818080004dc8e03090401000052cdc240206020001302380c24100302000e3701908200c0400130e030a040040c04001c06b601030100009baa806120838810007559f4200c0400008e00018489e0c040018240c04000261702380c24100302000a9701848200c2080036e034b908381004001c06140803010000bbae806100101810007
  | 7, 0, 15 => 0x5d80c24080002826e030a33c18080004dc061408020000a09b80c240606014001370904018080033008e03090401808003a1c061208030100073b80c2442030200013701848203b0302000e1255840100005011c00030904010240532a806120802000e6701848720c0400026e0309080200807829dca03090401808003b4c06120803010247
  | 7, 1, 0 => 0x6300c18080004c2ee03559f418080004dd54030933c100009b8000610060200079601848200c0403d12eb101848200c04149c681208020000a02380c24eb08030100f70185024100600036e030907c200800165c0012080201e0a02300c240c0400026ea701848200c0403c7ce00018500c080004d8241608030100002380dd2121c03010007
  | 7, 1, 1 => 0x18401808001142ee1d57048200c04001d56223e8401808003bc0061208030100070184956080002826e030815018080005dc00030904018082d300c200c040002e2676300c040c0400026eb101848200604091dde03090400c0800380ddc1208020000a701910240c0400026eaa01848200c041a1dda0309030100009b80c24ab0602000ec7
  | 7, 1, 2 => 0x5500c68120801800e1255888200800029c063409020000a09bbc806ae08030100075880c24ab0400014e0001848100f0504d80612083c4180800380c24421e84018007018482c0c0400026e4901850200c04001c061001030100022b80d5c1408030100072204844100602000e030903010006604dc06102a0081808003848202a0602000047
  | 7, 1, 3 => 0x2480c24ab0602000e03090a818080004dc0066090401808003048200667820000475d80c7a100103000e0309040bc0c04001da00309030100009b80d2e1221040100f70184818080004d5ae0357048bc0c04001c06120815018000db80c841006020000e70000c20080002858cd601ab8200604001c0003090400c0500300c24100602000f37
  | 7, 1, 4 => 0x7b00c24100602000e0309108a80c04001c0644210081808003800681208018000460000c040c0400026cbb0198c200c04001c0612080181000733b4c061208020000a701849ea0c0400026e0309041460c04001c06127a030100009b800060c04000261765a848200c0400008e00018dc18080004d98c03090ec180800380006021503010006
  | 7, 1, 5 => 0x1850200c0400058e030806018080005dc00031e840040c07b2ec062001030100072104018080005c08e1208030100059811c06120333c100009b80da81232818100070916156100602000e030a04818080784dc061210040180812380c88140602000137018f556100103000e0309040100005185c0612080181000763848200c0282000047
  | 7, 1, 6 => 0x1840700c040002eeaa0187c200204001c0697091087608003b64061208018100070184030020602000ebb01950040c04001c06b509030100009b80c24f906020001370184820082080014e4208008180800011d740309030100009b80c24102a8301000709080200c0403c08e03080081808003e1c06f7090400c0800380cc6ab0803010007
  | 7, 1, 7 => 0x184818087d80026e03090401808003e9d62031b84018000db8000602060141000601a5c24100400112e03090301000099b5d540309030100f09b8000634090180013601840040c0006c26e0308008180800385c061221040100075380c24106f020000a73025c24100602000e1408030100009811d76030a040180800380c200c0006c26177
  | 7, 1, 8 => 0x184820180600036e121084018d704001d8c030800818d70038488410060003604701848200c7f82000e030800818080038dd62030800818000dbaa8061006020002c70188156020602000e12082f0180800011c06120803010007f380dfa1208030100076300c200c6b8002ee03090401808003f1c061006020001771bac406100600036177
  | 7, 1, 9 => 0x1908040c0400026ef201848200800029c06121d830100019b800062001030100f601848400c0403c26ec62484818080004dc061612840180800380c28ab08030100075d80c245e0602000e0309040180800405c06420602000130bbbb8241006020000470e84956100602000e030a048200800029c061006400100016380c203b0602000177
  | 7, 1, 10 => 0x1848200c5202000e0308030100f0b8b1c00030a040180807b04844100602000b3701880200c0400058eaa019f4200c04001c001f08008100002334c06120803010527018487a106783000ebb018483e1004001c061208030001b70bab0061208030109f75500c841c0802000e0309040700c0006dc0612082f0100044b80006120602048136
  | 7, 1, 11 => 0x401808000b008c030833c180800039dde030803010000bbac4061406020001370184818080004c7eebb018f0200c04001c06420f870200800380c250208030100071a04818080004c08e0309020000a098f9c061208030001b71b80c241003030102472204820060400008e0009030100f09811806340a040180800380c24100635c10417
  | 7, 1, 12 => 0xc280c0006c26c120b0400c0800011d54030801810000bb80c240c040002675701848200c0410566eb101c14200c04001c06120faac2008003800061227040100066e80c24106782000e1208018180807811dde0308008180800380c244206000361375f00c240c0400026e0309040180800411c061208030100081b80c24101d830001b7
  | 7, 1, 13 => 0x184821070602000e03220099e0c04001c061208150100005380c881001020000a7018ac841c0803000e031e2ac200c04001c0612080301036763800fa100602000046019102008000282ee000187c04080004d95403080080c08003b50241006020000470184884101502000ec60184810000504dc0706090401808003afc06100103010007
  | 7, 1, 14 => 0x1841c40c040002ee1208030100030811c00030602000131630000634090400009601848210a0602000ed60185018080004dc061208030100084b80c24a6080301000701848206a0602000e125588818080004dc061406014100009bbbc061208030001b7018482008000288ae03220480c080004dc06140635c100009b80e101208020000a7
  | 7, 1, 15 => 0x1848210d0602000e030803010007305dc061255830104109b80d2e1406020001375d00c24420802000e00080080c080001180610030301000163848200604000260470191024100006c14e036a04818080004dc061216840700800380c20027103010007018482c060400026e0309040180886001c061208030110b0038002006040002e046
  | 7, 2, 0 => 0x1c3c24100602000e030a2f018080004dc24d52c0401808003ab0061208018100070184820060400124eaa0184884100403dc00030907c7608003048200c6f020000470190838100302000ed30184818080004dc061001030100073380e1c20010301000701840040c04000b2ed601ab8200c0006dc061006020001711b848200c0410400047
  | 7, 2, 1 => 0x5880c2008000282eef201ad8200c04001c06121004018082938000602030200013601848200c0006dcce1409040180800011c06127a018100009b80c04cf06020001370184004080002826e0309080720c04001c00030302000130bb00c3e101d8081000701b3c18080004c2ee0308020000a0985dc000301030100030b00c240c0400026617
  | 7, 2, 2 => 0x5d00c24060400026e030910820bc04001dba0309040180807b80c2c1c0803010007018499e0c0006c26e000184004000d8298061208000360a09b80c88120802000097090301000098f808e030a0401808000f9c000308000360a0bb00c240c6f020001375880c24060400026eb101840040800029c061208030111000380c24160833c10007
  | 7, 2, 3 => 0x907c200c0400008e0309040040c04091de40309030100009bb58061004000141776300c28100602000ec60184820d700029c06120803010240bb80c241006020003370000c28020602000c030a04818080004dc061208020000a71b80c243708030102475880c24100006c14e97090400c0800011c070e1e0401808003af806122104010007
  | 7, 2, 4 => 0x9040040c0403c08f0809040180800011c062909040180800380c2410328301000722040040c0400008e03100f0200800029c2410060201e1702380c24100302000fc701848200c0400224e00018487606040019ac0309018100009b910200c040002e04701848200c6b80196e0309042220c04001c06121e840180009bb58061001020000a7
  | 7, 2, 5 => 0x6b00c24100006c14e0317048200c04001c06a809040180800380c24100629c1000701a5c24060400026e030803010000704dc06c909040180800380cf8120602000137018584a100302000e0309040720c0403dc061c08030100009b80c241006022260076980e0a100602000eb1018487a1006001c241006020004502380006140400014136
  | 7, 2, 6 => 0x18480cbc0400026e032203010000985dc0619090401808003800061001020000960184820080002426e034b8488c0c04001c881208030001b02380c280c0410400137018483e0c0400026e000184010000485d9620308030100007380c3e10010200059701848200c0403dd4e036a048841004001d62030e0401808003b4006122a03010007
  | 7, 2, 7 => 0x19087a100103000e032104004cf04001c200c04000261702380c241006020011470190820cf040002eed4090400c0800011dac03570401000053800061408030100066300c2002060201ee0001808180800115806b50e040180800380e101206020001370000ca8020602000c030915018080004dc064401030100009bb180610060201e177
  | 7, 2, 8 => 0x1ab8242d0802000e030904018081b001d58030803010000bbab0063708030100070184820060400112edb01848bc0c04001c06121b840100005380c681210040000a70000c245e0602000c035a910040c04001c0612080180a0009b80c881206000361370916084100602000e034b8489e0c04001c2002060200013023ac4061208030105a7
  | 7, 2, 9 => 0x1aa028100602000e000800818000d8118241006000361302380c88121d8301000701b5024060400026e0364850200c04001c067c0a030100009b80c241006320100070184884106780036e03090401808000bdc00100600036170232b00610010301000701848200c0403d5ae0308008180800249c06126a8400c08003b5806120802000097
  | 7, 2, 10 => 0x187956100602000e1221030100009811c24101d8301000023ab0061208030001b70185084100602000e030904018000da49c061410030100009b80c241006020011670184886100602000e0321070200c0006dd76031a04820060039240612060201e1370190840020602000e0309040180800455c062008030100042380006100602000266
  | 7, 2, 11 => 0xc760c040002ecd60183010000985dc06122107c2008003b1806120635c00137018b840100602000e030601410000985dc061206020001371bae806120b04010007018480c082080026e9708008180800011d740309040180807b800060206000361364b84018080005c08e000a030100009811800030600036130bb08078100602000047
  | 7, 2, 12 => 0x1a5c18080004c2ee0309040180500115c881208020000a02380c841006020002670190878100602000e970904018000d811c06201e030100009bb6c061208018100070000c243d0800014c0318908200c04001c0612100401805003ab006120803010247018b8200c040008ae03090ec18080004ddac0301030100009b80c040c0282000137
  | 7, 2, 13 => 0x184820650302000e035a848760c04001dde0309030100009b80006121d830001b66b00c240c0006c26e034b8482c1004001c061403030100009b800061004000140e6018d024100602048e03090ac841006001c063d080099e0c003aec061f080081000701a5c040c0400026e0324048200c04001c000349840180800300c28120302000137
  | 7, 2, 14 => 0x188020020400014e0322008180800185dac0357030100009bb180612080201e0a7018802008000282ee00019100408000298064409020000a09b80d2e1206000361375f00c2410060201ee030904018080045dc68121004018000238000612210a81000601809780c0400026ebb018401808000b1c681208030100f02380d780c0400026177
  | 7, 2, 15 => 0x18d024200600026e030803010004485dc00030a0400c08003000200204000140460904010000504c08e030910c205404001c00030914c200800300c281067830100070184820060601400e0008020000a0b811806128c8ec180800380c24bc06000361370184820080002858f1801848200c04001c067155840180800380c40026783010007
  | 7, 3, 0 => 0x4820000d82808c036a0482c1004001d5803090401000053af806121d830100070184820570602000ebb01840040604001e3403090401808003aec061003020001777b98024100602000e036a840040c04001c06121b830100009b80c24105a0301000701840040c0400112e0309008540c04001c06d50803010000bb80024060400026046
  | 7, 3, 1 => 0x1a5c8410040002ee0309040180800471c00121e84018000231815c1208030100070184884101d82000e030602000130b985c06126a84018000db800060204000141368d80c20020602000e000187c7602040018061208030001b44b8d0241003030000476980c2410060201ee0001820000a0985da36030803010000bb80c241f0833c10007
  | 7, 3, 2 => 0x184820f40602000eef01848841004001c063409018180009bac4061208018100f700070200c0400008c036a048760c04001dba0318840180800380c251f06020001370000c24000d82826c030103010410004dc00030904010002cb000061406020003e601a5c84100102000e03090423c0c04001c071d09040180800380c18082080026177
  | 7, 3, 3 => 0xc24650602000c030a00818080004dc06440a040180800380c252008030100070184818410006c26e00018487a0c0004d806970910820000db874881208030100070185018080004c2eeba0184820060403ddb60308008180800380c240504000141370184840540602000edb0184018080005dc000309030100019b00c24cf0602082137
  | 7, 3, 4 => 0x18489c100602000e03090401808001b5c061409030001b09bac4061006020006b701848200c0400244edb01848200c0006dc0612908401808003800060c040001c1366b00c2410030201ee000187018080004d806970907c760800380c7a1001030001376800cc6100602000e030b080040c04001de40309040180807bb9406120602000137
  | 7, 3, 5 => 0x1908380c0400026e030904018080048dc06161e040180800380006120301400136018482008000287ce036a9f4200c04001c061408030100009b80c240c04000262c701880040c0400026ec60184818080784dc063721040180800380c3e0206020001370188018080004c2eeb201848200c04001c247d08030100002380006120400012136
  | 7, 3, 6 => 0xc200c0400058c030303010000985dc063c08030100009b80c281006014100078d80c24100400014ebb01840040c0006dc0612920401808003aec0610060003617701848403b0602000e031a048841003001c06120f840100009b800061408030001b60000c240c040005ecac0184818080004dc061206020001349380d2e121d81810007
  | 7, 3, 7 => 0x1848207e0602000e032107c200204001c0612928ec180800380c241006020006176d80c24100400014e030a041780c04001da003090400c0800380e3a12080181000701bdc24460602000e031a0482c1006001d76030a030100009b8488410060201e04701a5c28100602000e030a0301000098b1c060203030100009b80c2410061bc10007
  | 7, 3, 8 => 0x184018080005e2ee030a048200c04001c061221040100049380c2454010301000701ad424100302000ed601848200c0786dc0003091940c0800300c6814060200013701908200c0400058e03570488c0c04001c9203090301041003800063d08008000a66b00c2002060201ee0309041e80604001dac0308030100f0bb80c28120400014137
  | 7, 3, 9 => 0x9380c24100602000ebb0184010000505dd880309040180800380c84100101810007019f024100602000e030a040180800185c061208030112600380c24100602000c1701a5c760c040002ee03093ac18080004dc06420801810000bb80c2008000282e2c70000c28100400014c030913c200c04001c000310008100005300c24200400014137
  | 7, 3, 10 => 0xc24421d82000cbb0184820000d829c0697090ec18000dbc6c061206020001370184820065e02000ed601840700c04001c24d5110401808003aa806100133c1000701848200c040004cebb01848861004001d54030833c10000bb8002410030201e0465d80c24060400026e03082d018080005dc061408018100009baec061001020000a7
  | 7, 3, 11 => 0x185018080004c7ce0394048200c04001da0030803010000bb800061003020002c65d80c243d0803000e034b84884080004dc0612080310208003ac406125581810007019c420cf0602000e0309040180800231c0612458401808003aa806120833c001b70185820020602000e030917c200800029c06160803010000bb800063c08020000a6
  | 7, 3, 12 => 0x185040100602000e0314840180800225c062001030100022b80c68120b0400c0075d00c24107102000e030800818080004dc061227830100049380c200c04000261770184a4a100602000edb0184818080004dd7603080301000073aec061c08030100070184884bc0400026e033e050200c04001da00308008180800380006100102000596
  | 7, 3, 13 => 0x6b508008180800380d6a10060200017722048200c0403c08e03090400c0800185d7603220081808003b40061208030001b7018491c100602000f2901848200c04001c00031e808180009b2ec06120802000097
  | 8, 0, 0 => 0xd2e10060200017700000061406020001360000c403c08030100075880c24100635c100080000c244206020001370000c24101d8301000700358061001030100076b00c2410060200013801848200c0282000138003580610060200017700318061208031ae0070000c20020635c1000701848200c6b820001380000c24100602000e37002c4061208030001b70000c200c6b82000177
  | 8, 0, 1 => 0x35806ae08030100070000c881208020000a701ad52e1208030100080000d2e1208030001b701ba55c1208030100086b00c24100635c10008002a8061208018100070184820bc06020001385d80c681208030100085880d2e120803010008002c406120803010247003bc0612080301000700358061208030001b701849567d08030100080000d2e10010301000701a5c24100602000138
  | 8, 0, 2 => 0x61004000141760000c24100602000ec75f3580612080301000801bb824100635c100080000c24100602000e6700000241003020000460000c681210040180070000c241071030100070004820cf06020000470000c681208030100f76b00d2e1208030100086eaa806120803010008018d024ab080301000801a5c24100635c1000801848401067830100080191024100602000618
  | 8, 0, 3 => 0xc24106b820000a701ba424ab0803010008001240612080301000701848841006020001780000c6812080181800700000061208000360a601848200c04104001385500c88120803010008002c4061208020000a769ac4061208030100080000dee12080301000700000061203020001365f00d2e1208030100080000c24cf060200013700000061001020000a60000c24100400014137
  | 8, 0, 4 => 0x1849aaab0803010008002a8061006020001778daec0612080301000800000061006020000e600000061c0803010006018482c200803010008003c806100103010007001102410060200004701850241006020001380000006121e8401800601c208812080301000800358061208020000a701b512e12080301000801848841001030100086d80d5c1208030100080191024200803010008
  | 8, 0, 5 => 0x5d2a8061208030100080191024100303010008002a8061208030001b70000c241006020002c70000c40100103010007018484010060200013801ab82442080301000800318061208030100f70000c3e1001030100070000c4010060200017700000064401030100060000c881206020001377780c241067830100080000006120802000096002a8061001030100075500c24100602000138
  | 8, 0, 6 => 0x1848200267830100086b00c2420080301000800000060c04000261760184820cf060200017800000241006000360460000c24107101810007002b0061208030100070000c241006020009270000c841c08030100076daec061208030100085500c24100635c10008000002002060200004600048200c04000260475880c242008030100080000c24420833c1000700000200c040002e046
  | 8, 0, 7 => 0x184884ab08030100080000006121d8301000600358061206020001370000c240c02820001370000c240c6b820001370025c2410060200004700000061206000361365d80c244208030100085880c241003030100085f2a80612080301000801a5c242008030100080000c200203030100070184820060602000138002c4061206020001370000c200606020001770000006020602000136
  | 8, 0, 8 => 0xc24d5080301000701a5c24101d830100080000c2410060200089700000241004000140460000c242008020000a78db18061208030100086980c242008030100080000c24b608030100075d80c245f08030100080000c24bc06020001370000c250e0803010007018d0244208030100080000d2e1206020001370000c244208030100f76b00c241003030100080000d5c120801810007
  | 8, 0, 9 => 0x1849aa42080301000801848841006020008980000c240c04104001370000d2e122104010007018d0241067830100080184820e20635c100085880c24100602000ec80000c24ab08018100075880c241001030100085880c2410060200017800000061204000141360046c061208030100070184820020602000138019115c12080301000801848200c0400026178002ec06120801810007
  | 8, 0, 10 => 0xc200c040002e2c7000000614080301000600000062001030100060000c242006020001376b00d5c1208030100080191024ab08030100085600c881208030100085d80c88120803010008000484010060200004700000063d08008180065880d5c120803010008018484010060200045801c20242008030100080000c281206020001376300c244208030100080036c06120803010007
  | 8, 0, 11 => 0xd561001030100070184956100602000138002ec061208030001b70000d561006020001770000c241001020000a70000c2410040001417701bb95c1208030100080000006120f8401000600308061208030100076800c24ab08030100080004820060602000047002ec061001030100075d80c24100602000138002ec0610060200017700000240c0400026046682ec06120803010008
  | 8, 0, 12 => 0x2ec061208020000a70000d2e121d8301000701848841c08030100080000c244208018100070000c24101c83010007000482002060200004700048200c040002e0476300c8812080301000800358061208030100f701a5c241006020009285d80d2e120803010008002c4061208030100f7018d0241006020001385880c24ab08030100080000c2406060200013700000063c0803010006
  | 8, 0, 13 => 0x610060200017600000063708030100060000c2410150301000700340061208030100070000c24100602000ad70000c681208020000a70000c241608030100070000c24100602000cc70000c240206020001370000c881208030100070000d567d0803010007002a806120833c100070000c240c04000261770184a1c100635c100085500d5c12080301000801848200c04000263e8
  | 8, 0, 14 => 0xc281006020001370000c8410010301000701848841006020001380000c841006020001770000c24100601410007000000634090400c00601ab824100602000e1801ab824101c030100085500c24ab08030100085d80c24102a030100080000d6a120803010007018482c4208030100085d80c24200803010008019102442080301000800000061001030100060000c24100602000137
  | 8, 0, 15 => 0x77aec061208030100080000c241006020006170000da81208030100070000c241608018100075d80c24100602000e3800000061006020002c60000c681206020001370000c88120801810007002c40612558301000700000061f080081000601ad4244208030100080000c244208030001b75d80c241003030100080000c24105e03010007000002410060201e046002ec06120602000137
  | 8, 1, 0 => 0xc241006020004570000e101208030100070000c24102a030100070000c8810010301000701910241006020001380000c881006020001770000c241f08030100070000d2e1208018100070000c240c04000263e75d80c241001030100085d80c241006020001780000c281208030100070000c2410063781000700000061001018100060000c241003020001370000006100302000176
  | 8, 1, 1 => 0x61001030001b60000c241006000361370000006100600036176019112e1208030100080000c2002060200013701848842008030100080000c200c04000261770000da8120801810007000000612060200013601ad4881208030100080000c881208030001b7
  | 9, 0, 0 => 0xc20020602000c030904018080004dc00030803010000bb00c881208030100070000c24100302000c03090419e0c04001c0612210401808003800061208030100066300c24100602000e031a048200c04001c000309040180807b00c24ab08030100075d80c24100602000e0357048200c04001c061208008180800380c24100602000177
  | 9, 0, 1 => 0x612080181808003800061206020001360184840100602000e000184820080002980697090401808003800061208030001b6
  | 10, 0, 0 => 0x6120803010006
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
  | 0, 0 => 0x3b8f23fe381f820abe47e38bfc207c00002db7ffdffffffff4920008003f8903fff810800aa240e38a04200000002db7f1de3c
  | 0, 1 => 0xfffff492038870c076fc0007ef7ffffe47fffffc207f30e23f0301f020fe247fffe04207ccf1dc0fcfe0fdf11c370071f81f7ea89038e2810800
  | 0, 2 => 0x1bf000003dffff8fe3fff81ffe0ee3c8ffde07f883ff91ffffff081f01c070001f8007fff903fffff080001c000001f80073f8fe3fff81ffe0
  | 0, 3 => 0xfe3c8fffe07e083ff91ffffff0803ffff84920008003f8903fff81080055dbf1c75fbdffff8fe3fff81fe20ffff8fffffff883f8fe3f4b01f020
  | 0, 4 => 0xcc388fedfc7f880006e000000f7e0fe240fffe04200000002db781de20001bf000003df83f8fe1248002000fe3f84920008003f8fe3fff81ffe0
  | 0, 5 => 0x1c000001f80003ff91ffffff081ffe3c8fffe07f880006e000000f7e0fe240fffe04200330e23fb781fe20ffe47fffffc207eaf91f8e28f0803
  | 0, 6 => 0xffe40fffe04200000002db7ffde3ffffff4920008703ff903fffff080001c370001f81f7c0701c0147e07dfffe40fffe042003f8fe3fff81f820
  | 0, 7 => 0x1c000001f80070070000007e0000fe240fffe042003f8903fff810800fe3c8fffe07e083ff903fffff0803fe3f8fffe04a003f8903fff81de20
  | 0, 8 => 0xfe3f8fffe07f883f8f23fff81fe2001c070001f8007ffffe3fffffffe0fe3f8fffe07f883f8fe3fff81ffe001c07b6dfff78fff8f23fff81fe20
  | 0, 9 => 0xfe3fffffe07fffff8fe3feb81f820cc388fede07f883f8f21248002000001b8000003df8000002db7f1dffcfffff4921f8807ffff23ffffffe20
  | 0, 10 => 0xfe3f8ffae07e083ffffd2480e2000fe3f8fffe07e083f8fe3fff81fe20fe3f8fffe07e08000002db781de20ffe47fffffc200fff91ffff810800
  | 0, 11 => 0xffe40ffffc42003f8fe3fff81fe20000000001c00073f8903ffff10800fe3f8fffe07ff8fffffd2480021c001c370001f81f7ff8fe1248002000
  | 0, 12 => 0xb6dfc76083ffffd2480e2003fe3c8fffe07e083f8903ffff1081cffe40ffffc42003ffffd2480e200300007000000007ffff21248002000
  | 0, 13 => 0xaa247e38a04207c00002db7f1dffc01c070001c0007000002db781d820001bf0001fbdffff8fe3fff81fe20000000001c0007000002db781de20
  | 0, 14 => 0xffe47fffe3c200ff8fe3fff81fe2001c070000000003ff91ffffff081f01c000001f80000006e000000f7fcfe240ffffc42003f8ffffff81ffe3
  | 0, 15 => 0xfe240fffe042003f8fe3fff81fe20fe240ffffc42003ff91ffffff081fffe47fffffc2003f8ffffff81ffff001b8000003dff3f8fe3fff81fe20
  | 1, 0 => 0x1c370001f8077c070dc0007e07dfffe47fffffc2070006e000000f7e0ffe47fffffc207fff903fffff081fabe47e38bfc207c0701c0007e001c
  | 1, 1 => 0xfe3c8fffe07f883f8fe3fff81fe20001bf000003dff00701c0007e01dffe3f8fffe3fff8c00002db7ffde3f01c070001f8007c0701c0007e01df
  | 1, 2 => 0xfffc8ffffffe083fffe3ffff1fe20001b8000003dff0076fc0000ef7ffffe40fffffc207c000dc0000007dffe3f8fffe07e08000002db781d820
  | 1, 3 => 0xb6dfc77883ffffd2480021c301c070001f8077c076fc00000f7e0fe3f8fffe07f883ff91ffffff0800fe3f8fffe07f880076fc0007ef7ff
  | 1, 4 => 0xaa277e38a043f7ff8fe3fff81fe20001b8000003df82a89038e28f09c3ee3c8ffde07f883ffffd248002003fffff49203887000701c0007e07df
  | 1, 5 => 0xfe3c8ffffc7f8f3ff903fffffde3c000000000035fffffffffffffffe0fe3f8ffffc7fff3ffffff4b01f02011c37002038070ffff3fffffff83f
  | 1, 6 => 0xfffff492003df83f8903ffff1de3cffff8ffffffff8330ee3f0301f7e001c07000038000ffffffffff1fe3cffffffffe07ff8330e23f030ff1e3
  | 1, 7 => 0xffffffffe07e083fffffffffff820fe3f8ffffc7f8f337e3ff037ff03ffffffffffc7f8f3ffffffeb81f820ffffffffe07f882a89038e2ff081f
  | 1, 8 => 0xfe3f8ffffc4a003fffffaea812800fffffffffffe083fffffffff1fe3c00188000003d8f3ffffffffff2800000370000001f7c006e00000021c0
  | 1, 9 => 0xcc388fedfc7f8f3fff23ffff1f820fe240fffe077881576fc2080e21c3000001455fb5fffffffffff81f820ffe47ffffff78feaf91fdf7ffde3f
  | 1, 10 => 0xaa240f7dfc778f3ffffffffff2800fe3f8ffffc7fff3fff23ffffff820ffffffffe07ff83fffffffff1fffcffffffd2dffc0fffffffffff1fffc
  | 1, 11 => 0xfe3f8fffe07f882a8903df781de20ffffffffe07ff83fffffffffffffcffffffffffff8f00701c0007ed7ffffffffffe07ff800000000000001f
  | 1, 12 => 0x1fb5ffccf1dc0480e01c3ffffffffffff8fc0701c00000000000000000038070fb8f23ff7f1fe3c001bf000000870c0701edb7ffde3f
  | 1, 13 => 0xfffffffffc7f8f3ff903fffffde3cffffffffffca07c000000007e001fffe40fd2c040000000000b4fe0fdfffff8fffffffff00701c0007e0000
  | 1, 14 => 0xfffc8fffffff8f3fffffffff1fffccde00fc0dfc0003bff3ffe3fff83f00000000038070fffffffff812800fe3f8fffe04a003ffffffffffffe0
  | 1, 15 => 0xaa240e38a077ffc000000007e001fffff8fffffca0000701c0007e001f01c00b6dfff78f00000000000d7ffffe404921f80000076fc0000e21c3
  | 2, 0 => 0xcdf8ffc0dffc0fffff23ffffffe3cffe40fffe042001506e02080021c000000000000070ff8fe3fff812800000000001f8007ea8fe38e281ffe0
  | 2, 1 => 0xfffc8fffe07e083f8fe3ffff1fffccc38ffc0c07c0fc006e2db7f1fffc00000b6dfc77fff37e3ffb7fffe3f00007000000007ffffe3fffffffe0
  | 2, 2 => 0x1bf000003d8f0000c00000007c000007000000007c000000b4800fc000007b6dfc778fc000000000e01c3cc388fc0c07dffc0701edb7ffde3f
  | 2, 3 => 0xcdf88fc0dffc08330e23f037ff03fffff8ffffffff80000000000007dffffffffffc7f8f3ffffffffffffe0fe3c8ffffc7f8f3fffffffffffe3c
  | 2, 4 => 0xffffffffe07f880000dedb7f1dffffe3c8fffe07e083f8903fff81de2000000000038000c000000000001c0fe3c8fffe07e083f8ffffff81ffe3
  | 2, 5 => 0xffffffffffff8f3ff903fffff09c3
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd00c6c0c90c2abbefbbfe3b7faefaff6fe38fdd29fc00001b6fbf7beffffff9241021043c0003ffc080100afb6eef8eddebbfc1246493f1ce3c
  | 0, 1 => 0xfb6e6db038c70c3fffc003f7fefff540dfff5b004eb34e33f0325f0aaf000ffff02004fccb1cc0fcda0f55104110071201442aad8b8e2934a45
  | 0, 2 => 0x3ff000007fbfffeffbfffbfffeff03f0ffc007fb03ff03fffffe013f0fc0f000fd800ffff003ffffe01000fc0d000fd800fbc0fc3ffc09ffc0
  | 0, 3 => 0xfd38cfffcb7c6abff03bffffe0103ffff19241021043f4003fff2c01005549d1c75b2d6ebf4ff3ff325feeaffff0ffffff3c03c0fc3f9001f480
  | 0, 4 => 0xfd790fe4fd7fa0000ff000001feeaff800fffef80403c124649041ce10003ff000007fb43c1fc6490408410faff39241021043eafcbffe9bffc5
  | 0, 5 => 0xfc0c000fd800abff037ffffe013afd39cfffcb7fea800fc000001fec0ffb62fffefd2d17c0e43f9001fe80ffc03fffff80456bedbb8e2974a47
  | 0, 6 => 0xffc00fff1200403c1246493f7ce3f0fb6e6db030c70bffd8bfffff4b450fc7f000fd839fc0b00c00cda0115ffc00fffdb00403c0fc3ffc09ffc0
  | 0, 7 => 0xfc01000fd800f03f000003f60000fab62fffa6d2d17ea003ffe9a0100f0380fff027c603ff003ffffe0103f03f0fff0221403c0243ffc09cf00
  | 0, 8 => 0xfd3fcfffcb7feabc0e43ffc09ff800540d00059000ebfffc3fffffffc0fd3fcfe4c97faabf4ff3fff2dffeaffc9f924fdf38fffee73fffbfffae
  | 0, 9 => 0xf03f3fff027ff57f4ff3ff325feeaf8390fe4a47fa13f5e76490408410003fe000007fbbc00001b6fb97becfffff924fda10ffffe43fffffff80
  | 0, 10 => 0xf03f0ffc007fb003edb9b6c0e3182f03f0fff027d603c0fc249001ce00fd3fcfffcb7d6abc1246492d1ce14ffc02fffff80407ff03fffc480110
  | 0, 11 => 0xffc00924fc00003c0fc3ffc09cf000d40d000fd000fbeb003ffffa0100f03f0fff027ff0c3edb9b6c0831c002c730003483957f5ff6490408410
  | 0, 12 => 0xf0491924fc710e3ffffe490468413f03e0fff027ef03c1007ffff8013cffc00ffffe00403ffffe4904484120000f00000000ffffe76490408410
  | 0, 13 => 0xaab6fe38a4d29fc00001b6fbb7bed0fc0f000fc000f3c124649361c438003ff000edffbffc0fc3f9001fe800ac03000fc800f7c124649361ce38
  | 0, 14 => 0xff80efff038040ffeffbf93b5feae0fc0f000d9000ebcb00fffcda01150fc0e000fd800bc00ff400001fefefd400fffff00403c0fcbffc09ffc1
  | 0, 15 => 0xfd00cfffcb004abc0fc3cf001ce40f0400ffffe00403ffdbffffff4b7fffc0ffffff804ebc0fc7ffc09ffd0003f1000007fbf3c0fc3ffc09cf40
  | 1, 0 => 0xfc6f000fd801fc3f07c003f6043fffc0ffffff804f000fc800001fec5ffc01fffff80443ff003ffffe012aaaf63e38b4d29543f03c003f6003c
  | 1, 1 => 0xfd3fcfffcb7ffabeafcbcf293ce45003ff000007fbf03f03db6ffe31fff03f0fff03fff0fc1246493f3ce3d02c0300034800540b00c06cda0155
  | 1, 2 => 0xfff8cffffffc6abfffc2493f1ce00003f3000007fbf43effc00007feffffc00fffff804bc001cc000000e55ffbfefffeffffbfc124649041c410
  | 1, 3 => 0xf0491924fc73843ffffe4904084510fc0f000fd8c3fc3fffc00041fed0f03f0fff027fe03ff03fffffe0115ffbfeffcedffbbc0bffc000d3feff
  | 1, 4 => 0xaab73e38a4d3957eafca49291ce040d3fc000c97fbaaaad8bbee9f7bc7fabf2ffca4ffb17ffffe4904084130fb6e6db038c7000b00c000d20a55
  | 1, 5 => 0xfd79dfffff7fefbff247fffffcf3c00000000005ebbfffffffffffffd0f07f1ffffe7fff3ffffff9365f4ba000000030200403ffe3fffffff1bf
  | 1, 6 => 0xfffff924107fb43c1247ffff9cf3cffffcffffffffab34ff3f0325feea0f80e000018000ffffffffff9cf3cffffffff127ff4334e33f6f2ff1eb
  | 1, 7 => 0xffffffffdb7d6ebfffffffffff5baf07f1f3cfc739f33fe3ff03f7f0bffffff924fc738f3fffffff3f7feffffffffe4107fa42aad8b8e3b74a6f
  | 1, 8 => 0xf07f1ffffe21443fffffcf2d3ce55ffffffffffffffffffffff3f7feff0039d000007fafbffffffffffcf5500011000000104000d800000030c0
  | 1, 9 => 0xfd79dfe4fd7fafbffe32493f1c028fabf2fffa6f3d141403030c0c3182000000c34b0c6abfffffffc49f590ffc9fffffff3cfffffffcf3f7ce7f
  | 1, 10 => 0xfaff3f3cfcf39f7fffffffffe8510fd7fdfffff7fffbfffbbffffffbefffffffffb6fff57fffffffffbfffdffffffe4fdfd2fffffffffff9fffc
  | 1, 11 => 0xfd3fc924c8738a3c0fc3cf001ce40ffffffffdb7ffebfffffffffffffcfffffffffff3cf03f03c003f77affffffffffffffffc0000000000002f
  | 1, 12 => 0xeddebbc0a18806c0a0141fffff924fdf38fc3f03c002d20015000006db038c70ffffffff3f7feff0036e000000c30fd5276493f5ce3e
  | 1, 13 => 0xffffffe4fd7fafbfffcffffffcf7dffffffffffa14fc00000003b6002fffc00fe4d9000000000006c9a0b45ffff1fffffffff03f03c003f60010
  | 1, 14 => 0xfff9dfffffffefbfffffffffdfffecfc00fc0fd80003bffbffe3f7faff0000001b0280507fffffffc488510f03f0fff0273d03fffffffffffffa
  | 1, 15 => 0xaab62e38a4debbc00000000920005ffff0ffffff3d0001004000400010ffc91924fdf38f0000000000030aaffc00924fd800003edb80000630c3
  | 2, 0 => 0xcd78dfc0d97c2ebffffffffffffffffc00fffb6804000000030c08318000000000000c30feafcbffe9a85000000000049000aaaafcb8e293fec5
  | 2, 1 => 0xfff8cfff127c603ebfcfffffbfffdcd38ffc0c97c2ffc1fc6493f1fefcf0491924fc7fbffffe7ff93f7febf0000d00000000ebfffcbfffffffc5
  | 2, 2 => 0x3ff00000738f0001c0000000e400000300000000540000006c080b40f049f924fc738fc0000030c0c3182cd38cfc0c97ebbfcb24e493f3ce3d
  | 2, 3 => 0xcff8cfc0fdfc2ab34e33f03b7f0afffffeffffffffbc00000000000a45ffffff3cfcf39f7ffffffffffffd5f0791ffffe7fef3ffffffffffffbe
  | 2, 4 => 0xffffffff1273c43c13ce493f1ce7dfabe2fffa6fef17f4243fff2dcf2800000000018000c00001b6c0831c0fab80fffa6fc603c0ffbffc09ffc3
  | 2, 5 => 0xfffffffffff3df7ff003ffffe31c3
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 58 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 58 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 298 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 298 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 298 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 298 then wireAt i else 0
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
  | 5 => 57
  | 6 => 1188
  | 7 => 2512
  | 8 => 577
  | 9 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfc5aa4eef8c7ba3cee33657fe9b9250de6ae9acee5ee5048ddce3b46d869eaf0d53a0700c35e8c85a8622bf9a7fed1d9a54e4e2fa33506a1a2ca3544a1b87637a10b8ee6a0967eeda01800899ede03b5960eacd093fd27598b38191b7e7e91a77807322c770c75c4752297817398ea14708de7ac6ddb9c206c1e6d68687cd7765a720c6b56b78bce5022ac0b4ef4086d4a665ce246f1d26744856db0409851553e743ac93e09696c3d40a3a33a1d37dd3686ea8e320356d82f3c5b812e75cdb0292afab8243f2b0f2318768e20ac405d124ba9ec0eb0591d0e9320ef0b6a0ea30b198d1f
  | 6, 0 => 0xab1918c0aa1e3fc0a8469830a810e390a7f7b200a5d7ae80a4389bf09fa4f09098078e5095fcedc095e84ee0955cb83091b5e6b08d7f62e086d40aa07c7e419076ef36e07477727071d274a067d1e3406533b1406482ed0061a40b0060ed48c05fcea2e05e626d405ada71c058c7dfc05827e59054946350509f16405041667047ec2f3046a18070446c58203fe10b503df1df803ddfe9703d88c74039208d60349bb5e0301199b02f4eecb02ed76e002e868f002c0550b02a31cdd0266467b01df7fda01c3bc7d0164808c015246ef012acba001236b3600c7cf9500c2068600bf18a700aaa47700a0b27c0089ca9e0073d8e300598859003eb7090039e59d
  | 6, 1 => 0x163af9c2160be5361603466915bcdc7c157554d5153dc90f153c883b152a424c152894da1515303f1512babc14e281d514d071ca14bc3c4b147d5afb143374ec140088cd13b13c8e13810b82137c55641324e9aa13102a00130a4c75129fea291287ee171262c7fa123ece331182c6e91143fa8510cf6e2e10847a161070c53e104584010ffbfffe0ffae7aa0ff4260d0fdffb8f0fd8e60c0fb71aff0f9a1f1c0f9098bd0f7f57400f4afbbb0f311da90f0d65a30ec4e7690eba320c0e8334db0e617f650e45a8800e2146200e1dc5440de56e540db3cbac0d397a6a0cbf84090c79d8d20c6661220bf05b6f0bd75b0f0bc24eb10b60e4340b540f4f0af02b65
  | 6, 2 => 0x1d0fd8151d06ba881ce606691ce2825e1cb88b5f1caa7c901c3f04a91c23e8ea1c0b1db81c040d611b88fd171b62bafb1b4b6a371b4991631b38f3c41ae554351ac720e31ab15de41aace10f1a97ec0a1a81704b1a6e78b81a3d41b81a3d0b5f1a3cf1781a0ec4391a0921041a04d9fd19f7a8a219a4c687199939ec1996d3a01965eb42195f86c5193396201916829d18e3578118c01a4418af80cd189c2528189b0450187f7397187836f718539f96184f26fd183e6d18180126b817ff43ac17ba9f9317aec27a17a261441782dbd4177c24c617789ce7174a0e44173a35251728727c171be9ac16c79ec816c0d6f21685f60a165c684c165b8a8316597d23
  | 6, 3 => 0x25c89a1d25550080254f9c34254f63322528a26824fc96af24d836c724d0f924249c71b6248fac64248274aa246d153a2402d8e523ee2dc123ddec6a23dbbc2b23b90a9a22c3483722b5f2a822a108ff2294a72b223a7894221248cd2208d2ba22085e9121f40ce021b7bd2821a84b1b217b3f7c21696fd6214cebcb21425fdf213777172110947b20ed7a8a20e5897c20ca173020c6194e209fa9bc209d397c204e0905201c965c1ffe7fd91ff2102c1fe5a0601fe10dfc1fd528dc1fbbaa661faa64fa1fa04fcb1f776ff91f138c0f1f09a8731e9985821e6501f61e5d01b71e1583461e06cafd1dd325a61dca59811d815c911d73bbff1d4a39ee1d2de721
  | 6, 4 => 0x30b17a1b305fd7f7305b3853301e1f2f2fbace592fa632362f53798f2f16dd022f164a2a2f1607bd2f0df2ea2edea10e2ed980092e8b01f82e852e2f2e6ef8a92e4fb54f2d5d805c2cf047572ca7cc942c9ef41c2c6ef2492c42e6152c37b6d92c1be2df2c0b622d2b95dbd02b42fd002ad82ba32ad5c3692acdcd3d2ab7fe012ab3b9702a96e67c2a89a6212a081f1b29fabef029c9f84529c4ab5329a22c432952ef83294ab6b0294380d52922c1e528d2f2cc28a212d0288899a128702049282537e0277f9105277c494d27389268272b4f0726ebfa1426d468fa26aa8fe9268628a4267565b7266ef157264c30bb264096a925fe004a25fa3fed25f6c2a7
  | 6, 5 => 0x3bcc4b8e3b7296e23b40aa033af245df3acbd1773a5ae8d53a5309ac3a3c85f83a34b9de39fb5db839ec9a3e39c1856939aa4f6c391d77bd391889e839149a7f38ddb53a388810c537ffebec37f2c06537ec5b7937be52ed37aeca81379a7acf376a5184375db7883725eb1e37002d3d36ecc90d36dd049d36d0589a36ca25f736a6dd2236a57e233655274435fe00a935f2a6ae35e35c6635dcd1bc352afb923529f46934bd92e334b809de34ab5128348d29c534808fc93471c1c234702ab834428c8e33c3fa0033b5f25833a8e90033a83f663399b397331f0a4a32eec14b32dbf56032bdf8ea326332c932603d58324f8518322077453206e4bc319302f9
  | 6, 6 => 0x468b66ee4640466d46175dfc457f936d45687807452d3a0445232a8f451a7cea447ce35544690c9c4461e4cf4459c9ea43d365e843cfd022437e409f4376da39435c6cab43303c88430ee41142ad9c6542a829fb42a04b524258771c421d8d7541d2190b41affed941a377674196dd6b418260784181fbe1417ae7e7417a81cf4173263f41204cd840ffdd64404b51253fda785c3f6dd6183f613c1c3f2a9de83f27a1e03f25fd303f2014ff3ebf5c103ea9be103ea9509b3e58abd83e51326e3de6e0fa3dd4f57e3dcc21b53d6e69073d5352743d45543c3ce2c1c13cdba1be3cda6c3a3ccc59643cc86f803cc117773cbb8e723c6e390d3c5d338d3c1a330d
  | 6, 7 => 0x50e9b62c50d92ec350c31e47508cbf0e507e37c6505d1074505c66ad501a0c4f4fadc8374f8270bd4f5e3d074efc4d434ec31ab64eaa6fb54e8ca6b34dbe32b34d9ac7bd4d51a4484d35b9f34d28be384d22a4a94d1bed434d152d484ca413f14c5724404c0423914c02f4b54bdbb7054b6882954b629fef4b58355a4ac5524f4ab900094aa3cfe64a8d70554a2fa79e49cfcaf549be38b949858075497e70e4497e0663496afadf49635e1a4957631148facd0148ec849148e6319848e58c7a48d88f4248d7a10748bfad1f48b9ec8148893a7a48583a2f482f81774802432547f0c1ec47ed9aea47a395ba476c87f44702b57b46e8fe4546e624f846bfb55f
  | 6, 8 => 0x5bcec3135b81d3a75b5b8b7b5b1531f45af05dc15aadc3b95a5c0a245a3cbacc5a1f1dbf5a1cf19c59c915655986a995596dfbe05953184e58ec517258bcfd2358b75d3c588b3e15585dc609582fda6758149a6657f3176f57efd00b5737fc8656dda2d956a49812569eafcf55cb209655b18236559b0952557e24d6553772a7552c42cc551f71d754f2d2bd54c4d49154955f8e54474a1554418b1c54137463540ef3dd5406794953cd093a539f0b0e5348e02153465784533b272453218092531903bb5311ad6052e6aa2f52adb8d25212b98851b796f651b2473a5182d9f7517d915d5164ba37514f93ba5145c6805140075b513775a4512f3cd15112c000
  | 6, 9 => 0x684aa46f6813b77b67ff537667566cfe6714b42166ad06a566a29674665d4abb665c0eb1661dc734661467a165fcb67365972c69658f18986565a5e66553f23b65529d7b654a9abb653d59ad6531515564d792ef64b9bad264b69d8264b207e9649bde3d6483ed3d6407e64c63d0ca6c63ac40796397f9a36390d3ff635e23ba632b41c66327452262a8a21262a649d5628562b1624dc04961da81d36186cf60616ac2cf6162e5a960c081b760ae891c60a1bfe5602f533660050ef15f84a60f5f52e86a5f32fcbc5ed3ac485eb62f7c5ea81ca65e46b5315de7f38a5dcea52a5dbc85955dba89105d77f8b95d238cdc5cf8f9555cd31a215c2985c45bf22aa5
  | 6, 10 => 0x7572798f754c86227524a36374e917c374a764047499b8d173fef70173af9a2373929358731a8d9a72ef6dca72c273e4729330ea728f9bea7289d0a07268d74a7259fb08724a031971c71b6c71ba49427137fbaa713786d97118a7c970fdaa2170c44dfb70b02e3b70338853701232276f6efabd6f64245b6f5cb9626f58cd656f14eb6e6eedfc086ebd57726ebc912d6e3cbd376e11d45e6de7263c6dcb9b9d6d9ab0fd6d6ef4fb6d32e3c06d211ecf6c9f13a56c70ac436c5e9d666c0b6ae06b8293ac6b49800c6b2ac9b66ab364496aac26a66a84c47e6a5676746a2c3f126a0f5fc769fd8b4569fc64d769d1e49469904ec969251cf96913460c68e12b94
  | 6, 11 => 0x87105d5586b6c868868ff329868a2ee886810dd985bed3228590fee5856a29a6849fcae684689b4d8443281c843334b883ff630b83e475778341e6cc83156b6782f225d881d0fbc78169c1c0811da4dd80d5b09b80a888ea80854553806fdaf28058a7de800509957ff605e27f5106c47f3dbb337e7658d47e1635137dcdede77dbb4e8e7db5add37d0936b07cd889d67c9b8e997c18d8067be36d2d7bdc9c767bc5dd8c7bab97a57b9617ec7b7980197b34b5b57b31fcdf7ae917d97adc7ddd7ac163eb7ab6d2f37a98c0657a86c7ca7a7af9627a0eec3279cac483796e7aac78fc8341779e754e7742741f7720ead275d13e9275a701c175a54db17599c6ae
  | 6, 12 => 0x98cd4e0b98b5198e9896d7f4984ecedf9833b31297a78488972ed42096ced10796c4db0596c3ff5296a6284295a7212b958d7a3095805ebf955e590394f7258a94b732c29391693f936ed02d92f9ae4292813144927d6846923c2777919631ea91258a3990efa89690b3dc7e8fe302948f968f418f7e14798f64f1b08f3d1f0d8f346e288eba4cfc8e5638628e34b9628e15b8678de87da08dc65bad8da6d3b18d9483798d71ad8a8d67a0128d622b388cb3ae2e8c810a2e8c78e2518c2977df8ba0673b8b8de4ab8a8c3d068a8acff68a7a9db88a37930d898667db89551f39894b7f008888c9e78825b57d881ae44f87fffa0e87c54cce87a2bd50876e723c
  | 6, 13 => 0xa8052d53a7d677dda7d5a60aa7c5efe0a79a5bf6a77f125fa7784572a76b4f4da71044f8a6f1e3d6a6afdc87a65948dca652996ea642900fa637fdd2a5e01c3ba54756e0a546155ca48b0b16a4853ec4a46bbd3fa3ae2a67a3722a26a3592dada2e5c90da2bac696a28e1110a1e799c5a11bc242a0ea90bda0673f13a03e3734a015d02b9fd8d9c59fc4c73a9fa94c2f9f977ee69f8901089f4857409ed2559b9eb63d339d937cce9d90fec49d4805bb9d46f8579c9cc6cd9c8f176a9c2ee3b39c1a59149b9360bb9b78968a9ae244799adf1fc19acdcadf9ab297509a87489e9a674b579a3d5f0f9a2800529a24c25c99a836bc9993192199165d999910c291
  | 6, 14 => 0xb63a373db5e26b77b56b4816b53b688ab4458a1bb42f347fb3bc8f88b371f52cb3096afcb2d26192b27cbdbfb27023c3b22b98efb1e8b922b160e5e2b156f43cb14a5a40b0b62913b03f05b2b03ee8f2b03b1c5fafd73875afad06b6af75466aaf5aa227aeeaa0d7ade019ddadda80f8adbe9532adba091dada75d31ad81abe0ad73aa6ead67c382ad0b0da8acbfa197acace6b4ac8e8faaac6e7e6eac5d29b1ac420587ac251fbdabd87a7dab99d814ab6e7098aa939139aa8e8ccaaa79392baa6c9f2faa1ffe4faa1bd188aa11a354a9d6dee8a98001f2a96993e6a9536fa8a946d5aca9032beca8ebb963a8dce0fda8745a5ba86b0790a83b811ea81954bf
  | 6, 15 => 0xc72800edc7244f02c71c9a47c6d23c35c672cac1c60fb460c5e6cc2cc581dd72c510d5eac4a06784c47d4687c463bb14c3947820c37a9e01c35653b2c2d474bfc251fac9c1cfb208c1afef81c0f31a46c0920075c0548d65bff74d00bfea19b4bfdf6e4bbfb78c2ebf80a1adbf5ffba6bf2ec3e2bebd2cbbbdd828f7bdaef150bd7d04babd48efe8bce4ffc7bcd131e9bc4e80dcbc49c6babc430e99bbbbc9e3bb584484bb390764baa9114dba63bacbba5fe039ba5899e6ba499880ba2a9221b98347cab97fc8ffb9796c09b93fc994b8f9e672b8b93385b8a170beb864fe22b7c8f818b76000c0b75e26bbb724fb4eb71ad0f5b71a1d14b6cccc4db6705d8e
  | 6, 16 => 0xdb1625bddad6deb1daca455bda1c9b5cd9a47bd8d9713666d96fbea0d96d85d5d966c903d914f263d8dd1f58d861b21dd86154c6d8441a71d840ff80d840a72ad830a26ad7277818d70ad8e7d708d53cd5bc5852d581c8ddd534436ed500d448d4516868d4080751d40746aad32706a1d316ce88d2a6e815d27785aed2663688d2013d1ed1f44fd1d1e7e5fad18e0737d1260529d09d91c4d07330dbcf994254cf4d6758cf0e59eace8f36dcce4a41b0ce364cb6ce36379fce20b3f2cd812822cd5e9d91cd0d9aa2cca6c93ccc8e9686cc0050b3cbc5a530cb8e7597cb6d1c57cb68cd03cb41e915c99b541cc8a647b4c8a02e25c82d8d10c7807e31c75cace6
  | 6, 17 => 0xf3dd572af35091caf1f05dbcf1ca16e7f1bfa95ef15d8e07f12fb2bbf1248b3df0c8f861efbddb23ef6bfffeef4a02bcee894bbfee807901ee631cc1ee5682c5ee2d6990eda11d62ed26dfe4ebd850e4eb7ec180eb68f5f5ea7e41d9ea408428e9e4c2ebe9153832e833d6eee81cc55be8197b1de7bb418be6a2ecb4e6812ac3e5554c3ce515852ae49552b1e3d70c28e3a6bb17e3835021e36f892ee3637c56e319d0ffe2f55d2ae2f3729ee28a8bcde1ecabf5e16df81ce0b33483e0addab3e004a31ddf3a5626deddbc76debcc174de98b4a0de49ca79ddffd2c6dd82b20add5cfbc9dd580b4fdd2400f6dd0601eddcbbc79cdc6779cfdc0b2512db2c04c2
  | 6, 18 => 0xff1a6c23fe5dd65afdf4a2a0fd97e0eefd380cd7fd0bffa3fca6220bfc6bb8c3fc1db866fbe63620fb5fa56ffb484188fb428c45fb3b3221fab37660fa709931fa1cc2c2fa14b28bf9a347d9f96563ecf94acfaef8fe7812f87d7e56f83057d3f80f9ccbf7d1e6c6f75d89f6f68f704ff637757cf61649e1f58f2c4bf576b647f5522529f51cf611f450ecc4f404a472
  | 7, 0 => 0x3ef618d03edab4903e0152903c35d1603afd08103ab96e403a034c00371beab0354cea90342ee7a03393f1b0335143e0331cac6031b206b02fbbdeb02f5fddb02f2322f02e42d5302db817802d7693d02d3625402d338cd02bbe333027a6b3d0265ec62024c1d8d02463e470244bc38023e56a5023451e40229321f02183851020343d901fc194601f9a20601e2920c01dfe0b301b60d1501b19fba019f51af018c69430186bbbe01796131016d7b82015c99440135cd9e012d94cb01271ba701189fc6010e8861010c7f3d0104396600f26ece00d64fc300d639f000bcc88900abd30d008e8ae40089d4c0003aa60a0026f05f00252651001528ba0010041b
  | 7, 1 => 0x8028ac807f908f707cb813407c6446507a1618d07983db6078c51520789c35707540f08074e33b207493bb1073325e0072330e4071ebcc6070bfb8c070b8f38070b6e2706f02b1e06dff6ef06a25d2d0694c235068dc3d406858b01068464130674bcee0672c3e8066f5b8a0648b01b063e067906378bd00626d89105d3351c05c6c8a205c56c0f05b8ad5a05b329cf059bca5b058c8cb80567fa51055e9a900544cdf605406a460533fba60532d23705050e0104fa6d9d04ddb57304d064d104a65b0d049fe583047e8d150478c4910472e2a804715e16046f3483046cf47e045ed36e0451cc9a043502bc0431f9f9042978390414a877040ae3980402104d
  | 7, 2 => 0xc10da480bdcd57b0bd8e9610bd00f4f0bb355150bb25d320bac83940bab8a350b8caf690b70e1e80b66943c0b45d6cd0b236e970b0d46330af5dfad0af505e80af1588d0ae4e73e0ad79ab60acc9fe20abdb32f0a61674a0a5db90d0a49c2db0a3bf23b0a3a77c00a200d4a0a1c88f40a17f4570a1153a30a10e9490a10d8e10a02080a0a01adfb09c8552a09bad19109b242de099238a409646595095b5a84095537f9094a91aa093a3eb9093426e00931d263092d9a5f0918ed4008ec0de808e5298e08cb9ce10895d519088c05a8088b9c37087d45640879d88b0869cb9a0858ef630843698608359101083137aa0828fed70821344b081968b308147536
  | 7, 3 => 0x1073336b106e2b61105736f1104dd56b10397e0510391595101cf3100fe704c20fe3bfab0fe3b2550fcc143d0fb89c5c0fb172a50fb0fbd70f88aeee0f81db360f78e0f80f4449ac0f232de10ef2837c0ed96cbf0ed4fd100ed40be50ecd7e060e86711a0e6bfd880e68f5ce0e61175a0e5c11b30e5b66e90e41de8b0e3cb5fe0e2e37a40e00d3cc0dfad3030dfa82c30dfa5e580db6ae630db3a33c0db329d20d9adf510d52fdb80d4fbf520d4b6ee40d37803a0d359d660d2f75e70d223ba40d16ec7b0d0bf7290cf080320ce919930ce5f69c0cd494d50cd3e9650cd1b97c0c7d955a0c79ed370c76b2fc0c7515ce0c6e29a20c5f52d20c4940080c26e5a3
  | 7, 4 => 0x14d1b9a314c1c47914b3ce6e14afea8514916fcd147387c814393080142d93f51425a52614061e1d13fda56313e81e5613c54b9e13b6ff7f13b639f413b13c8e13b0034913ac2e7a138eec7e138bc72e1383ce7913495b611345c7c51335f19a1332ca011324cfcd131aa0e812ed65f812e4a74a12c399d11288b0461280b1f6127c8ce5126595bb124c5a83122391de1218d9d3121028171205328f11c9fc59119dd04e119a20571194d57e11932b7911747449115edf181158bc8d1149f2221142bc93112ec5f5110b03ac1100bba210fbdde010de65df10dbe27f10d38fbd10ae9f6f10a36c52109aa943109959ad108d2ef010873aff107987501074af06
  | 7, 5 => 0x196f6736195d9a231954cdfe19464127193d834c19324a89191c8807190359a218f4e10a18e1ea7318b9a84618b922f518ac88f918a28870188cd130185ae160182077a417ec8ed517dc41a817c6a0d017bee38a17bd685317bc20f017a485a017919cb61783d36c1769b970176707ad175e3bd21747ce401740cf13173f8ae7172a701e1714a0de170706f51702826616c4ecbb16ab874c16a0d74d169ad4dc1682538b167ebc1d165fcdf5161b6076161ad8331609134215fe579715e78dfc15dc7c8415befc2915b8d2ee15b739501585bdc915653d6815613a26155737d015554fd015522f701532251d15303b88152b3c7115236ee6150f2c6714e8740b
  | 7, 6 => 0x1e0058df1df39f961dbf2e791daf8ff81d48e0fa1d2535041d1a31a91d14779f1d11d4f41d0c61251d0839f91cfe81b51ce606691cd3240c1cbc6c011cb84f4c1cb356241c9476741c9385c61c92106b1c7f660e1c6ef0421c6686f61c37ab3d1c166f5f1c1160c61c0b1db81c0377111c02e4e51bf318101bc617d11bb8628c1ba9074c1ba028781b9b06e31b96e8611b9359a71b8f4bc21b77905d1b6452c51b3926621b330d1b1b2fe9a21b29613d1af0de741ae554351aa0a2381a9a638c1a939d131a76b50e1a42518a1a3d0b5f1a331e701a28899f1a2448241a1b5c1a1a0a201f1a0397ba1a01450519efb07319ed676819d6e25419bfab7f19b45c24
  | 7, 7 => 0x22f2103122eebb1f22a39c5a228dce74228d43d42287964f22877ab2226708832261afbb2254b62c222383cc220099e721f0ebfc21d6d25821cfe53d21c1edf72185dc3721677a512161cccc215485e0213fe88e212bd5322125b1672118d8ca2112506520fb4f1320e5768320d83d9920c975b920bd10b420b6d82820814bc42059c65c20471f29202b40b22016bee3200894921fcef5c61fc5a0211fbf3a5d1fbbe0da1fa9b9161f9438771f3e6ac91f1839611ed2190f1ec8cee61ec8b1a91ec8714f1ebc9cbe1eb42d881eb1f0a11eabde4b1e9a33da1e9569231e85d81f1e6e6ef41e6c77dd1e68ac181e56cbc31e495c2b1e2227861e1b2e8b1e0c97d6
  | 7, 8 => 0x26ebfa1426eb9b1626e3a35526c8b5c626b60929269d0485264ce74e264570c026385dd626230e09261ece912608b5c725fd7cc625f6c2a725ee89d425ea28ab25e1efd825d1910e25c5d19325c5372925a2fee725a0c8bb257d279f25746db32572009525613c15255eaa502549209625438452252d085224d5ba0324d0f92424cb8b5524c4815c24c45f2824bff09524bc32c924a4de90246a0b8a2461748c245b4e2e245793272455a93a24469701242a74e024268d4b2422aaa3241f0d4c241a19e723f07cd123e95a4623e2c13923bab69823b90a9a23a558352399309c2371f15e2363757d23439c882343251b233bab09232fdfb722fc9bdb22f46308
  | 7, 9 => 0x2aca669f2ac5b9242abf74ef2abd67d12a86217f2a7f6c962a71985b2a46a0712a3e98622a081ba929ecb9ad29ebfa5729c9f84529c9cb4929c5ba6329c132f629a617f229979e4e2993f944297400f8296a6fd9296764912956b74429548cee29444417293af7802935e7462920d6ee28e7f4d928e54cfe28e1a4fc28e07b2128a5bcb4289d25b3289b7f93289b697328908bb7289037b8288b90f02885da4d2870857728688a6f285eafc8285080302841347c28412658282ec36b282e9b58282e0aca281e7a9427dab32d27d27a5a27c22b5627bf8f0327bab72927ba96aa27b90c3e27a28a2927a100942794709c2787c1a32773e486271b4c152710ba18
  | 7, 10 => 0x2efbad942ee9e7722ee11b4d2edd7dfd2ec8c57f2e9119ab2e80ed852e54e6e22e3973762e2cb24b2e23cb902e2316352e1add622e11824d2dfd8d012df638d02de3d37c2ddbe4da2dd5e4112dc9d3762dc41def2dc35a212db8ca292da497092da2fbfc2d94efba2d8369372d6782ad2d6062742d528c3d2d40691b2d3b72e82cfd4cb22cf695192ceb381e2cddb00c2cd48a3e2cc710002cbc57412ca863242ca409f32c9d909e2c6fea422c6b86e32c60eef42c5c49402c39acb42c2e786a2c13df762c08fd222c028ebf2bdf030a2bc4046a2bb7e6892b77caf02b42fd002b411ce62b3290202b11c3da2b112ef82b08aee72af6c6882ae3339f2ad82ba3
  | 7, 11 => 0x337098c033641e9c33513a603344a17a331102a83310bcf433102a5c32f5b1f632c69f3432c2068732c1423a329a94e13294060a328aacd03284d74d327cd224326f6bb331f3ad7631dc9a3631da1a7e31c427d731bdaf9d318261cc31740dfc316e3c87316df46d31673d073160bdec315f0dca315de65d3146060b3120f069310a344830fb29e030fab30230fa01e730ec4ec230da716d30c4844930b2f0f530b17a1b30ae889130a656f9309c69e3309c69a1308f3f3f3062345c304e44793044b910302f8f99302c87ea301c9a44301a4e322ff39f242fbd13812f9ebac62f953ec82f903c322f7e31ac2f76da822f4995132f2d333f2f244e602f01ae5d
  | 7, 12 => 0x380acf453809d1e037f723b837ba5ddd37b2cada376a4f69375cfd24374100aa3735bf5a371be0213710213e3705812c36ff322836d40a5d36cca85f369ac00b3675237c36586b763620a03035e94e9c35e35c6635db239335d968a535ccf2f835ac22d835a9294735907712358f846f35895b04357d82c53574f688354c0f9d35389f97352b23713509393735017f8434ea9d8534c730bd34c3851934bd92e334b3dda734b1b4a734aeaf24349e1f6a349161cd348ee9a334866aeb34835fc434647388345c48993459aef93457b94234417343341b7b79340c055d340559ee340164af33f8bf9833e033d933c1281c33b8d61b33b8069c33b3dc6c339a4d6d
  | 7, 13 => 0x3d35d18c3d249fa53d1e50623d1bf2473d082bd83cfa499c3cf4fcd73ceaa2313cea94bb3c7eb0e93c771e663c5fea2a3c4b2c0a3c3a00f33bfbc27a3bd23dc43bbb8b303ba453603b9f59253b6fd6b23b6671ed3b4b9e023b4344503b22fa393b1437703aef4c653aa0418d3a9cdd1a3a99cd023a987e5d3a91acbc3a8927f03a84352a3a6372fa3a5731083a46f6ad3a1fbb533a1a85c33a16705a3a046aa139ecf7dc39c1856939ad638a3977cb6c3966569e39636bd7395f96ae393fefff3926c766391f6c3e3913ae5c38f9f1d038e99df938de45a838c12eb93899b8e138879a07387cf5323873d4223872f208384956683841a9a4382d8f77382b4aaf
  | 7, 14 => 0x4222f01b421d8d754206349d41ff453e41d7fe4d41c887f741c4469841be98b9419ab8da4197cdb14183d824417ae7e74177f9114173da3e40fe68b240fb2d0a40eb18a240e06b1a40bd4a3540bcbb6b40ba3bb3408d44064089a5e94087a18d40811af0407374da405e5f21404a4d1940423fab403aa2ec4038e3473fe11e263fd89f2f3fc6f07c3fbcee743faa68c13f9d94f43f9cafd83f96f1e83f8948a83f74bb453f4dab573f36e8fe3f02c1643ef2c9303ee60e733ebf5c103e965d583e51fe3b3e41d5433e2a98cc3e2424c43e1439d73ddf19fd3dccbcab3dc8296e3da473e03da22b0c3d9249203d82fb2c3d7093d53d51cce33d4e78a53d43831d
  | 7, 15 => 0x483be76748304bb347f6dbed47ef23c547e5621747c09368478ccd3c477912bf473a9da3471241884704685f46da305e46cd9c5046b7c89e46b17d4546a5aa9346a10b894698d2b64697f60b468dba0f468a34434667b1cb4646e00c460067fd45d63c9845b5059c459ded534587ac7f457fa756457ce102457b42064566e49145661be64561370c4559b20f4541e84844e39bca44e3171544de045e44b5620d448eeb0144832bf2447f4c8044637b7c444a90b0441fad5c44016bad43cfd02243ce667f43bdd24743a70ae5434f22964340b35a433fa33f4336437e42b870d042a5c7fd429bb67042885ed242881f14426ac36b4266f78e423d3c4e42348f4b
  | 7, 16 => 0x4e2e2ce84e10be834df76faa4defa2b84def43ed4deb64974dd9ec3c4d7df7ce4d5516414d5415874d453e1a4d2f3c8a4d1ca3d64d194e6b4d0e53624ce69ba94cd1a6274cae6cf64c9d082d4c70991f4c6a49da4c35789e4c2e2dab4c2c62d34bf1bf454bd2a7664bd2582b4bce73ae4bb6a0f34bafb81c4b550f714b4480574b39c8124b2460544ae809a44ac781234ac694f44aba723d4aac3dc34a55b5c64a4cd7ba4a4cbebc4a23df284a04c69849e27c2d49ca391f49c16cfa49b6faac49a0cb71499b5245498aeb90496451b7495faea749476e954909972048d0566f48bfad1f48ae4b2648a30f484891aa7f4888af374860daab48583a2f485598bf
  | 7, 17 => 0x535d66b7535d4682535c56845359b3fb534612f9532862f053272c7c531903bb5310cae8530dd69552bed35b52afc25752a1d44c52996d67528e4a48528cf084527acc66526c9b7d526918bb525ccee8524b30b6523d7d9852368d0152131f6c5212b98851d54e5151ba44bf51a7e82b51a7318a5192c0e751790cd0515d39d751529dc4514147d0513f899f50fcb6f250d3428850cb4eac50c1bb7d50af841c50a7d0d1509f8ca3508168075048a4f05047ce895014009f5008758d500480924fd1be924fcdfcf24f6a86b44f5b60db4f55c1734f0a1a614ee29ddf4ed591294eabf50f4ea2fe414e8e76284e8393474e5aaf8b4e5a8cf94e3c11704e2ff7f0
  | 7, 18 => 0x58d6963f58c7437a58c2ef5958acce9758abb94a58a7c8105892eb4b58871ddb5843ca84583699eb582eca5257e0996b57dde31c57ace7465789f01b578136a3575946075735f67a5710d06856fb2fd856d56a0656cd3b8556cabbf056ae68fc569d4e595695158656590b955657083356382b025638135156337c84560409b255fdc57d55f8209255e9c3d355e2aca655d43d0555cfbf3655ca845455b28f385593c3105587457c557ef276557784d655689785555672e1554860d6553eb09b552ca0295522f6105511610f55023f4054d939e754c84975548cc5b554617bf9544daeb95442b9e754373f3553f8e5f453dc75bd539e2506538a579f537f76e6
  | 7, 19 => 0x5e6b51f15e49ca315e1f89135e1f58e85e02f9755e0044cb5deb6f4c5de69a595dd9aa5b5dd275755db7a25f5dad139d5da496675d7e13575d6c2dbd5d6a7c935d5ec7d35d470a605d42352f5d317bad5d017f515cf326195cf0c0825cd2934a5cc5a5c95c8886c75c7bdf605c6aa0065c60339a5c4c78935c44b3105c3510c85c14ed2a5bf745775be329745bd8f5bf5bd0ba145bbca14c5b96d7675b8b47325b799ad45b791fcb5b62bd445b60eb4b5b5840ee5b26af105b212d615b1760205aef23a75a96d7c95a6c9d4f5a4eb54a5a3cffa55a2e99a55a20f6e85a1cf19c59fc5fc259e3c8af59d8d2e55982a76f595f3581595a2df7595493d55943b165
  | 7, 20 => 0x639a5bfb63965c28636b9dfc63629167634dbc1b634d1597632c8d19632afeaa632a33a462fec6b962ddcc1362b1239c62a8a212629c0816628c736e6245d479623567bb6232122c622dc1b5622d0e09621549f26214668b62088a6161f7222a61862c03617ef17b61548674614cfa4861431a3c6139bdd861319c3c611b224a610788a560feacb060e5b79460d6c19560c081b7609ba7106088d7de605ea918603fd012602ebcf1602bde88601d50b96013f4555fe54eea5fdec53c5fc7fb7a5fb0106b5fae7b465f92df765f7d4ca35f7c77c85f63a4c65f4a1cf95f48864b5f13a1b05ed0c0195eca5fea5e88f3ec5e7bfcba5e7afffb5e6df5515e6d15f3
  | 7, 21 => 0x69de091c69dc4ea969c1909169a77bb769a4938f69904ec969548d246913460c690b0d39690950a268ff83c268e6a22a68c3f13e68badc8d689777d868930505688da7cd6877f1a26845c13367f8c41b67e36ec267d44f0c67bd3c8767a5dec4679b211f677670876773c1ad6767de4a6752281f6742a7d3673d759c6722ad00670a5f7466f87fdc66eb5a2f66c0728d66ae51336684cbfb6684c085667cc29c66704cbc6658320f664606fd664278a8661f5eb76608c41365e93dc065e8cdc865dd2eef65d5f467657665f0656b230a6564da556539ae4664ef0a7e64b7656c649434126483cd40644ffd27644adac26438425e63d45e7463aa72a8639d7a81
  | 7, 22 => 0x705ac54d704a6590702f46e17011bd716ff442ca6fd9346f6fc727d96fc2e55f6f8f93f16f43ea976f2eb18f6f28c94c6efc04706edf7c9c6ebc912d6ebac4046eb51e9f6eac48236e9fdaee6e7696f56e73d1506e6656486e6252416e42516e6e2c414c6e0e8d8c6dd424e76dbdca856da035b16d96c7aa6d567dbe6d1b550a6cd332bc6cd1684b6cd163926cd020406cb455396c5e9d666c55ce416c4a4ff06c383a706bfb747e6bee9c076bad69396bab9a0f6ba8875c6ba0ff156b89a1b36b5844706b3af8516b024b4d6b02182c6afd64966afb3f026ad963c86ac0491a6ab3a4a76aac26a66a9f8caa6a6b8ad86a5e658d6a3c92c16a38ec4f6a0ced6c
  | 7, 23 => 0x772c349e770282c076fdca5876c3c04676b68f5476ad2a74762fc5e0760b2776760a0a8f7603a2dd75f83f6675f001ec75e78e8a75bec1207590c5d17579e848753c1a0574f44fdf745b7d897446e12374391d8f74066d8f73ff5c9c73fef91273fc53a373b7125c73b11193739f2b39739d6ef273722950736673f2735fe3877357c99473545ea8734c9f76732cb951732864177324106172e5912a72d87a3472d043c072bc21e472a340cd7279e761724243a3724106097224683271fe46de71fe05ed71ebea7c71dd02dc71cfa26f71c71b6c71afb552717d774a717102b971541dde70fefdf270e3dc6970ddc82b70d1106770be61217090f4657084376f
  | 7, 24 => 0x7ce672987ce0aeae7cd3c63a7ccfd06b7ccd82057cb55eb97ca79f477c9f7e7c7c7f02d67c3a52057bddeb747bd66e1b7b585cdd7b50240a7b28e4477b21d1797b12766f7b103aa87a9eb29b7a98c0657a6bf5b27a32e6c479fd2fbd79fc07f679f15f8f79ef6f1079ee01c979e8c04379e0877079d8c9f47978bf7b7976ef16796641d9794a88ee7947fe6c793f01e379141aa0790a25d578fc834178ed3ff778ebe05e78d9184b78b94480789627c67891b1e4788c2ff57883f64c787f1faa7862d6897860e6397832cb7578205ff5780e15a17806e96477ee46d777dbe41c77d9cbd577cbd18277917805776f492b77496a097742741f773a3b4c77323623
  | 7, 25 => 0x83e2915383b647ca83b31a7d8374ea798352eaf4834f3693834619258341e6cc833e3f82833dca22830a5b7d83079e278302b3d682ca2daa82c500a3828ac9e3825befa9824f20f681f11e4c81db2015819b4b088197ca2c81976bb08160c73d81573a698130b7408130b34b8128f3f381227ad18119fa02810ac0a180fac72880f16ac480d5b09b80d3e754803e5d8e803070bd802b755c7fca39d47f7cb5047f56da637f2d943d7f1dbf9e7f18940b7eeda02d7eed37017ee6282e7e9f37be7e9642097e6b005c7e32563e7debcb257de5e2f37dcfc2677d87da7a7d841d297d80ec7b7d64f10a7d601b887d22d1117d0d29257d0c8cbb7cff47577cf70da3
  | 7, 26 => 0x8ac1d3288aa94f158a78a1178a7535398a1656d28a03303a89c1bbc68998ffc98997b8878952d79489469bc48928487389148cd388e7509e88dd4a2e88d65ada88c3bb4f88c355e788b6d63c88a299c2888b0dc68869664f883d7e078833f551882ef63a8820d24188097a6087d2acaa87ca6cc4875a1cb387499d3087303edc870c485c86e3b0dd86dc7d5786bb989c8687ba56865f7def864c3450862f3cd3862ef2218618a37a8601f2ff85db428985c3ca7585b3ccb185b1d8b385ae6d3f85721f6a85437c808539b2dc8528d8d984d8e40084c8f40284c593f084831b2684611fef842d67aa841e33b9841cbaf9841bc32384135e9583eaca2683e67b1b
  | 7, 27 => 0x916da47e911bcb6190eb9e8f90b4d92c90914d19909044389078869d9071a97c906c05739061903f90600b5190312b629007a5c38fdac9c18fb464b68f8b65ae8f7e12498f7bf8f38f632cd28f2f8aec8f215ec08f1787398f0b34bc8efac92c8ef0bda98ecc8e8d8eb7eef38eb32b4a8ea6f8748e87d5f18e3d634f8e26e5f78e0d0afe8e032ec18ddbb8e98dabfb228da284ba8d9225708d915f9c8d7aed198d15c3858cfc4f0f8cefa32f8cc0460f8c89107e8c86d0e28c7cbb378c5fd6378c5bef5b8c3a62658c095adc8bd6858c8bb9cc5e8b9a7c8c8b793b1c8b5b94bc8b566f888b3698a28b3625d88b34a47b8b2f2b7f8b1cd1a88b1498e28afce0bc
  | 7, 28 => 0x99729ca9996bf053994fc5ae9937be1a991a12f1990ffb6b98f5fe4c98c6cc9598a41970989a6e7d989252969832dbef979e9579976c8913973e73f5971329b996f519d996b2df22967edfc8967c8c2e965f0d41964c72dd961833bc9606734096019b37959ee858958c4db595826379957c0518957a9ecf9553881e954d6df694ffd3a394f6110d94e374be94dbd1b49489f60f947cc7b2947c97ec9477edca9466b5f39437e563941fa72293da0a2093c41c01938b73e29340ec70933fa5099323bdfe9307f6f892f9ae4292dddd6d92d7306992b2562292acd3a9923924e7922628d291ffdd0791dab36f91b813ea91b313469191cef691869cbe9180cfe5
  | 7, 29 => 0xa0cf4c71a0cbc47ea0ca5129a0b577d0a08598c0a072054ba057b4f4a0365c29a028cb9ca01eb416a006866a9fd89fc89f8a2bb69f57d0349f38c2149f31eb719f2debc79f06ad0e9f0470209eb1c3c19e9dd29e9e7b41be9e36b0469e33d4ec9e1230a79e0e03b69e09f7d49e0665df9dfbf1269dfb40999de491ff9ddb005a9dd4a0cb9d7453f39d3e8f329d14bd429cebfdea9ce83a339cc4bb989cb54cea9caed7489c72f38f9c5909559c44bee19c1e45d29c14133a9c029e899bea9eb89bd8f2ff9bd4a9df9b0132a19ae162019a78a26b9a6ee7c19a56ee569a4815a89a3fdc749a35c4ee9a1c5bfe99fc75d999d737a199bb987e99b7a33f99b262be
  | 7, 30 => 0xa747b3a1a73eccc8a72b3a68a7153f15a7070867a6ea9da8a6a15732a699bdbfa697cd48a640a41ca5f87e3ba5ef21d7a5ba2e26a59d7b87a5592595a54eaa70a4d4300ea4d35194a4a77a7da451de7ea4507c48a4484375a42a80b8a4234630a406231da405a7e1a3f6f2dea3d1a40ca3cc32b4a3c7dc90a3bde632a3bd8ff3a3b74bbea3a1512da375a935a36b1ebba35b4c3ba32c9765a3268cfaa317fe4ba30f43b0a304b735a2f4105ba27fedfba2701509a261a1cea241a4fda23d3a6aa2281965a21fe092a1ff3317a1c9ba37a1bcf586a1631c33a15def42a1462399a13bd84ba13530fba12c4feda11d5534a101dc92a0f9ab16a0f982e0a0d289fc
  | 7, 31 => 0xaed25b4aaeacd1bbae8e3c58ae6c4ac7ae49084eae43e66cae313aa8ae1ac566ae08364cadf5efeaadcd7a96adb1d04aadb0dd5dada685f3ad46fd09acf4fbe3acaaff11ac8550d0ac737897ac66ee6bac4ef3ffac203c81ac1dac39ac139c47abfc1d0eabf9e0bdabd01660aba8a088ab56251aab3857d5ab3462c5ab28cf69aaf7e2b6aaeb53bdaacf5dd2aaaa4cddaa939139aa82d705aa793710aa6baa8baa570985aa452991aa256134aa18c738a9f95003a9c8f352a9b126d0a9536d8da94f8894a946f7e0a9087ba8a8ef89a3a888922ba86cfacfa8612d33a84a90f6a80feb7fa807e656a8006fd3a7df1306a7db6d6fa7d2085ea7bd96cba76199bc
  | 7, 32 => 0xb6c4937ab6b5f28cb68d3f41b63e8ff7b62c130ab5b461f1b59cf503b5902909b49e1f0cb488f14ab448d8a7b426fbacb3c9235ab3900297b388a5f5b36c0fb2b369e4f5b320141eb2d2e266b2a359d7b2a00218b29c2d66b26a3914b23ccd8fb2069b61b1f1e989b1e016edb1d56b86b1d2b0c0b1aea035b1ae4ff7b1a29070b18e5e9ab160e5e2b158ad0fb1514e89b146b474b12e1caeb101dcd9b0f208b0b0ec7e09b0e9a2f8b0e89d2fb0e0351cb0dba452b0c4a235b09ea48db09a7092b08e6291b0680ef1b067750fb03b1c5fb03a3b95b035935aafdef203afd73875afcba01eafb5dacfafb405dbaf6ed1d1af552038af22a460aef34419aeec9bca
  | 7, 33 => 0xc2d9f928c2157f87c1fec366c1e7bfecc1be98e2c0fa32ccc0aa5d7fc0a94172c0a7fd53c060915ac04efcebc02871dec00e3379bfdf6e4bbfad3a07bf9c689bbf851e63bf12365abefb92b4bedb42d2beb3ccfabe769f18be4ef8debdc4d661bd3004cebd16353ebcff855dbcd157bfbcaa66f3bc885194bc4a5b57bc2fc6b6bc2ac193bbfcd59abbecc5edbbb4f983bbab8e3cbb7c85dabb6fe28abb68a802bb5f66ffbae07fd0baa52b5cba9c640eba75ae73ba601c8cb9f78960b9f6f76eb9dd9279b9b21282b97a58bbb96455b7b9645222b95bf854b954389eb91f90c3b8cf998fb7f96484b7eb87e9b7d97460b758a4ccb749d50ab731e415b6de244b
  | 7, 34 => 0xcd359d45ccffafb3ccfb1ad9cccd1d36ccbede5fcc90497ccc86101fcc6e980bcc4e89a5cc32a41fcbe3f5aecbb71234cb7d4e04cb7c3922cb78c448cb619c20cb50d9e6cafa3d40caf302b8caea07e8cadaf296cacfaa16cabe2c2bca4f6eeeca286de4c9fb379ac9d473bdc98e47ffc9014a64c8f98b0cc8e2cba9c8d9291ec8d2d539c8c9026fc8a647b4c8a02e25c89976bfc7db80e1c7b58e37c7807e31c71fc81ac68acfd0c654fc98c62c8e1bc62abf24c625ebd0c5c197f6c58eebc9c554b442c532c1fdc524134fc523cb63c4fbfa60c4f4a60cc4f3c18dc4e571b1c4cca2acc4b98e87c463bb14c4278cbcc3bd1bebc368bb42c2e83803c2e7ba3d
  | 7, 35 => 0xd7db0a89d7d7b214d7c698f7d7ad4458d76dd3b0d70ad8e7d6c7c103d6a6f4fdd5f89068d5e6dcbdd50030ebd4dfb9a3d45767fbd43cf526d43a869fd41e742ed3ff0dd7d3da6768d38a6377d36d52f2d35d4250d32c2bd5d31e59f0d2f50777d2e2b363d2d200f6d2926a41d257e8b9d222218ed1f4f67fd1ecf0c1d1cce4d6d175aa0ed16ca0bed148f398d148aa12d0e632a5d06ac56ad0232a15d00843b7cf584eb3cf56e5cacf2e0516cef6ca7bcef39fbccee27a34ced0d38cce8f36dcce8a0b2ece5b66c8ce4d754fce07748ecdff893acdfbffc3cdda9734cdd100f8cdc8ba32cdba5a30cdabd9a2cda89e8dcd745328cd52d7cdcd4803e3cd43454d
  | 7, 36 => 0xe22f2387e20b1b97e1b29b41e19503d1e187d3eee1631c54e151bc94e114b5e5e0ccd6f8dffcea57dffb16f0dfe4abf0dfb96348dfb4a78bdfb21a6adf856fc8df1cb809ded551a2de8ede08de49630fde3eff09de262b8edde58fc0ddd031a2dd82a33bdd580b4fdd4c907edd2a8101dd193586dd076004dc851221dc04b77edbebff0fdb818df6db27b5cbdb1bde6edb00be62dae3d806dad071e6dacbcc35dab6ff36da655f17da551605da130d50d9cb3932d98f9349d95b6233d95733d7d8f58235d8ed43cdd8ec627ad8df48fdd8bf10e2d89dc0f6d884a5c7d85d2fefd841a5abd8316a54d830a26ad8286997d825c4b2d80abb2ad7fdd228d7eea344
  | 7, 37 => 0xefe08298efae6c75ef88549def2e9b0fef13d2e3ef101cd4eecfb947ee0d2566edecc577ed6973f8ed231185ecf983c7ecc5cb2aecc20354ecb8906eeca4c727ec7b339dec72facaec55144bec4ae460ec2e758bec027d90ebf3dd49ebdaeb21eb9cc9cdeb92c6ebeb7e1f2aeb49207aeaf3f069ead54e4eeace13c6eab44034ea659074e9a376e3e967877be964c3aee941164ee93d90ece8ec7e77e8ce7feee8b77c74e89ea84be818f2fae7bd6f55e767ab89e73905e6e728674de69551c9e604fcffe5d3fff0e5c458a1e544eb0ce50d18f3e4aea01ae3e26edde3bb2178e3a89299e39c52d4e37f5dabe37a237be2b6868be29557f5e2923d9de28a04ca
  | 7, 38 => 0xfbc7748afb738f5efb71c623fb6b568bfb272483faf397f8fa63f832fa4e962dfa01bf3efa0187f4f9fd09b6f97762a1f96ec0c5f938d80af92dd199f91c22e6f886c02cf87e8759f85e6061f84bd891f848f742f8456696f7c46fa3f7a99bfff760f6a9f7568747f7559c39f6d3e3f6f6c5c63ff6af865bf642186cf61f6178f61649e1f6045146f5dbf51af5ae1a73f542c7dcf503e897f4fa1d32f4f6b232f4c296b8f4a423e9f48e01d5f488d54ef42435d0f3b7051cf376b6cff37209e4f341bfb9f24880d0f21bf636f1e406f9f1dccc71f16d981ff147f2cff1350785f1248b3df0f5d40ef0d31038f0be3d76f09c95a9f0857a5ff05e0487f047ce9c
  | 7, 39 => 0xff86098aff6b8c42ff1f3eceff1a6c23ff123350febafb1efe6faf54fe5a13fdfe5029c1fdf4a2a0fdb1938ffc8bca0cfc4e747bfc30d494fc196fc0fc02cecf
  | 8, 0 => 0x1183fcbc117fcfcb116093e1111d5c611101c9f510eee49c10bcd6ce109989db108a8de8106602d20f970d4b0f88aeee0f52f7e70f1c517e0ed96cbf0ed133ec0eccb7400eb2ba8a0e5b66e90e532e160db6ae630db3a33c0d359d660d31a8270d2e3d660d2c2e290cf6d6570cda57470cd29d6b0cc8f8e50cc838990c5bdf350c0c577e0c041eab0bedd9ed0b8bbf6b0b203b970b15b6280ae68dfb0a5133e109efeca509c8d28f0907828d08cb2a350879d88b08719fb80801277907a389060790ca2a07852a5a07695452075d3abb07540f0806940e550626d89105a02dba0499b2c10426a54102f5fddb019bcd0d0193adbd01737d88011dc737002f4827
  | 8, 1 => 0x241a19e723d4986c23937e852358f6eb2232fccd2205790020bd10b4204508b5202503f91f96edc61f505e561f28e87e1dbf2e791da0f8bb1d43fbd41d42c60e1d291e511d22f2e51cc1ea541c7f660e1c3bd1d81b9b06e31ad3e37a1a52295d1a3039c41a1b5c1a19edd2a919b15e6819959b0d1983ef5b19728323196926bf195708111917953718ed5c0818b98c2017c2485d17c0281517a485a0178028051742223f174164871703b38d16c885cc169f5cd9167ebc1d161ad8331599e57a155b070714c25be7147be17a147387c8144456111439cce413ec0a33133606d9131d3b5412d88d1712a036a6126ac74e126595bb122bc8a911f546a611c9fc59
  | 8, 2 => 0x3f1911403ef2c9303eb72f933e7442283e51fe3b3e0da1cd3d88f5423d7b1e3a3d4e78a53d0bb5b13d084ce73ce7d84a3c8ae61d3c5cd0913c1a330d3ba453603b8c25f93b6b92a33a4a87f939dbea50392a1219387f886f386dc6753860df7e382614fb380b1a5e37fc88ca376a4f693661bf25358f846f3578c84e34bca48e33e83ed83263f9b831b30d7c3116eaad307f0a6530797d6f3069bd2d2ff1212a2f21b87a2ee9e7722ee5f83b2ea7d59d2d7c3bfb2d6782ad2cf45da32c33b3742b5379482ad2a9b42aa950482a5066c5292e66d92900b4f727a4a97827928aca27819342264ce74e2566d73a25029ba3249d63ef248349f2244d7067242a74e0
  | 8, 3 => 0x52652dd552377d0751f0701b5111b38450c1bb7d509cfade5046c4424fed6a864fc5f4ae4f85907a4f4e6d214f1c75a54f01e97c4ef5be6c4ed13bb34e31041e4dcff4e94dabcdca4d2f3c8a4c50a0f34be20cd84b550f714b43cfa04b0d46544a93910d4a0c99e049e5240849c137dd490e14d748be36e947aec13b479295b94716cec64704685f46e757da4667b1cb465f78f845d1eda1455fb1d04541e848452bb7f644efaef6449d41de448b584243cc4196436b49e542ed440f42de074342a809fe424b4c7341cd32dd41a234a6417604ab4125de8a412582f0411da5b740b9cff8409f8ab44038e3474026c499400015073f9ad3953f643da43f521ef6
  | 8, 4 => 0x6aeac5db6a314b076a0e5a806999900369904ec9690b8184690b0d396874221a67e36ec2679e3ab86722ad00664a2e4d65c285b8655e0be1655be55d644d15206438425e63ff7f4763d8096f63ce0236630363cc62a89ff7620d6f8d61b3740a6139bdd861318505603fd01260364b426013f4555fecffb25f938c875e4f53365e4e7aea5d017f515c6c86d75c5597f65c4884d65bf8a09c5b8a9b545b7badac5a910ab559bf3e13595bb8d458871ddb58652e3d563d6c9d562852a05619d07f560409b255fdc57d55da7180552f3dc754bb116253fc1e2653e9ff7853d9433553ad13b6532b31af53256908531903bb5310cae852d41b9452c6dafb526f455b
  | 8, 5 => 0x8899f1fd881c49d687abe5728726336286c36049868acfaf85db428985a3bc0f859d96c6857f377784d8e40084d0ab2d84135e958402ce3783d13bd983b31a7d836a9b7e8302b3d681a2fbbd8130b34b805efbd8804dee4d7f82a65d7f1e4fa97e67abc27dd7bdf57dc3c7c37b9abeb87af98ef17ab727867a7938dc7a51c30479ff8fe97985c0977937382478ba6f2e77cbd182779b444e764d3db575a337077584e2737500c0a674e1c74f749f06a7742c1b03739f2b3973793d2472f58c2c724ff73c712a2db970e422b0700149d46ee55b736ebd78496e3ca8b56d97aec66d7b8cdc6d16df326cd46e566bf88c416be3cd786bd02c766bbf6b7e6b5b14ca
  | 8, 6 => 0xa4c92733a3dc3944a022680c9e34edaf9dc6e8679d3b975e9c0a3ca09bed4a379bea8a5f9b87d20b9b237b579a8d182a999e3acc99661cd8991cda3d98e639c898c8770b97e4107297de4ccf97b7adba97a2ad88977c745d96f519d9966e67f0960bbbd996019b3795f9626495b97c50958aec4594ffe11f94dbd1b49452b81d9437159c93a06ffc928a05769242763791ffdd0791869cbe917f8e9791505196913e368f911bcb619097011990600b51903af60b8ff96af68f95124e8f8b65ae8f0950aa8cc0460f8cb80d3c8cac4f718ca877188c90870c8c5bef5b8c5ba5cf8c53b6888b9a7c8c8b3625d88ac1d32889785c7f88f2ca4188c3fb8588a3b6dc
  | 8, 7 => 0xce904c00ce63f497cde6a237cdc8ba32cd52d7cdcca5cfb7ca8c625dc98e47ffc9123a57c8f91191c77d5d96c68acfd0c6579413c629c73fc613a061c5547d17c5164b1ec492f2f4c1ad5ec7c0edcc81c0a94172c088584ac060a091c02871dec016ba9bbff74d00bebd2cbbbeb3ccfabe2c3e52bd4946fdbd15572dbc41653bba7a062eb95ca379b940c30cb93140c9b8db3bf4b750509fb749d50ab6c9277eb5e0fc76b19e29acb0b62913afabcd08adb8d1c0ad48081daba7945fab7128a0aa793710aa70fe3da9d2705ea9536d8da906a98fa7de7870a7697e48a7420870a6ea9da8a6bea662a643b4c5a61c3eeda5ef21d7a57263d1a558841ea4e7f955
  | 8, 8 => 0xfed07470fd1304b1fc453af5fbadfa39fb3c38d9fb1f7172f9554771f92dd199f8437cc5f36e4cfcf303e5cdf24622c7f1de1c4af05ab396ef2e9b0feeca28f2ed6973f8ed5a8c58ed070007ed03ec8bebe13684eb1c83beeab44034eaac3b0be9f6ba3be9a9cac8e8f3ed30e778fdfae7311744e6918e0be6527f1ce4ee680be3cc9162e2760958e1edd638e03fa7b4de7c5035de262b8ede199192ddce86eeddb2f137dd8613dddc851221db2c04c2dabcacbbdab6ff36d9e2caf7d963f390d95733d7d7ca020fd7c1c93cd71460e3d6a4388cd50030ebd4c65289d48d31c6d43a869fd24ac501d175aa0ed0ab1f49cf54f589cee4c42bcedaf033ceb7c1d8
  | 8, 9 => 0xff33d146
  | 9, 0 => 0xf9554771c68acfd0c0a941729437159c8ff96af68302b3d662a89ff74e31041e44efaef6448b58423d084ce7196926bf19570811
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xa0a106418146081320c0a106400c60400058c82032a99005181a140c430c061064004605803150c3016828062980d240c430c0618a018a60241420c83028411803181460c9320c09924819060545420c83024802c6418135108214c08000001420141240c83026281886180b2090018c09900b210604003200a2048a18062980c60c9030c069260218602c8240023026002c86180d140c430c06180a21a6024123108302
  | 1 => 0x708000000120400000b218402005150c201000000108000150304804000000001400244c82040002403102000d4204808006400c4060000006106000240510180000000000004280440800514c82030000409101000910388100000000008d820508302c62128418143148434c0b0a84190605903140c30100000000028008401881a100b190604d821508302c021a86180e2101320c0daa64014607883540a303
  | 2 => 0x40710100085028804000002420a0005109204000240110180114204808006a814408000180a204001a0011008000a0488040064024408003400c201002100310100012038810000a12240600314c82030022a07100800c90488100003014404005400d2010020205102000d4244808000000420a00420c820200122011010014024480c00a6022402002500e202000000000080101038804000b08240400520c5204
  | 3 => 0x7082800c00188040000190210000280e20200122051010008c018808004a01c406004540a20200028489020010c0388040064082404000480a2040002401101000144348040020982404003141220400014071020011502881000a2990404001040e202000004208300002038804006481440800430c82010029884900800d5028808000621840200000000020000003080000c800880800a01a24060003012201
  | 4 => 0x2180110080114038804006880c404002041220400004091008000504881000a612240400450c5201000040510121548314c100006192402003140a20400202031020011432480400a01224080031402204000000000380012008810000702440600320022030002c64101000000284140000000010005010d201000a2051020010803880800a0a18402005250c2010000000001800c804880c00000142060035081203
  | 5 => 0x12203101000d402480c00489904040032406204000a2071010008532080c000100c40200520c52030002405101000c803880c000001420c002440e202000040510200109320808000501c406005308120200212071010000604880800a418a404002400220200190051018008132080800640044080024081202002a0409010001203880c006a014406000080a20300004031020010c028804006280c406000080e204
  | 6 => 0x82641010001201880800a818a40400240c820200000000048000e0488040062a1840200450852020021005101000000284110a6402460600214c82020019084901000850388080028804404002100e206c299005181800c504880c0080990404004250820264024031818010103880800428044020053091203001aa0510180094038810006400c408000008c1050000c071020008102881000001902060032051202
  | 7 => 0x6400405181800c93208080001014402003440a20200090051010000201880c008a014408002400620200192071008000204880f0a6401460800520d12030010a091020008c4208080003004406003240c20100082489010000000001800a099040400204062040002a071008001502880c002a810404002300a2020010809101000c500880c00a6202402003000a201c29900918200085008808000481c402003140a203
  | 8 => 0x2908690132016214c0c34640246060051508202000180710080094048808004200440c002540e203002286490100002018808008290a402003200a202c41aa2098200101018808006a02240200320912030002864900e20c5008c10004a88240400214c12010019003101000d4048804000301c40600520d12020000c07101000c8048808000001c20c000000a10200024071010000a048808000001c202002140a204
  | 9 => 0x184290080101028808008610a40200214122016499009181800c9028804004288240400214122020000c05100800410488080040a10404000281220400228051018000602880c0086a18402002140e2010000c0910200108104808004600c402003440e20200012051008015020480c00480144040000084109001a2641010000c4348040080a18402000081220400118091008000012042400208144040035085203
  | 10 => 0xc122641818000a038807108a9826080032080203c418a0718200149030804000b2104040050109201000aa841020008504480400642104058532012303c428a6418200151320808000301c40200520c12030018062900e1548314c10000701440400324c820300190409010001201880c002a814406001540a204001026410200041420808004600440400350852040010a6410200085038810006a10a40400324c8201
  | 11 => 0x7081800d1008808006a10240800038122020010a841010010800880b2a0501c606004040a201000828490106948314c1034a2990608001050d2026402c649818010d4308080028990408001440e2040000a03100e1548344c10008a18a4040040406201002026410200105028808008a882404004040e2040018007100800d4008804008a102406c80180a30300210429010014c424808004281a402c804802303
  | 12 => 0x18205101800c504880800000a220800001051010000003081000002444100000024204002150c20100000848808000034440c000021220400000841020018203102000003244080000210204000010c10200000040820000004840c0000100206000000e104000000908200000344408000008220600000c81020000020882000000184100000122204000000e10200000208810000004840400002182020000085105
  | 13 => 0x1080800c5028808000000420800000851040018a07102000d424480c0000004204002040e2030002c42900800c932081000a099040600000d110400000648808015132081000000a22060000002106000000288180085404804000010a204000540a204000008088200000028404000018a20a0000105103000000308180000104404006a12240800058c8204000000308080000044408000008220c00000c8104
  | 14 => 0x1a2641018010132080c006881c406004548520100228609008000d048810000101c406003440e2040010a829008000000840c000018a20600324852010000082881000c5028804000018a20400000c11040002a051010010102880c004080c4060000085103000006488200109008810000010a202000010d1020028a6410200000314410000019220600000811040010a40900800c5320810006099040600204c8203
  | 15 => 0x1a805102000c9018804006281c402003250c201001920910080081018804000001a202000001110100000808810010d00880400861024020041402201000006288080081048804000021020800144c8203000a207101800c900880c008082440200104c920200000868808000024440c004881440600058c1204002906090200000024404000000c20a0000041105001a2031018000020440800608144080000081101
  | 16 => 0x21203100800d10288100028814406000000c1010019203101001094308040084824402000000d1020018205101000163148100000098202002040e2040010a07101801412148040008990404000440e2020000080881800c814481000609904080032402202001a2031020000020440c000000a202003240e20400212429008000904880c006481c404000008d106001aa2090200000304408006080c40400000c1103
  | 17 => 0x4881000c902880c008080c406004040e2030021a01102000000144080082804406002040e2020021a011018008502880c006480c40600018122010002205101000c1018804002a814404003240e2030010a09101800c1430804006082440200454c1204001a264102000c9028808006290a408000000910300000288810010d30481000001902020031402201000220310100000304404000001a206002040e201
  | 18 => 0x101101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x641805c0d03412058150341404c12034110400f0380d0300b0100a0240801c060140400c0200400
  | 5, 1 => 0x2c0400d0ac1f0a82906c0d0342809c260942408c220842007c1e0741c06c1a
  | 6, 0 => 0x1244811c321184511043108411003f0f83d0f03b0e8390e0370d8350d0270cc320c4300342f0b82d
  | 6, 1 => 0x17c5e17432170270c85b1683b1645815c561545414c521445013c321383e1342d130400340d12c4a
  | 6, 2 => 0x1e4781dc761d4741cc721c4701bc6e1646d1b0490e86b1a8691a04f19c661946418c621842718054
  | 6, 3 => 0x120432348c22c8a2248821c86208522148420c79208811a8771e0660fc801fc7e1f47c1ec2d1e808
  | 6, 4 => 0x2702d0c86326c832684f264571ac83260800c88325c96254940cc301249324878244430ec9023c8e
  | 6, 5 => 0x128211d079124ad070ac208ab2a8a92a04029ca60c8a5290a328859284272803f27c822788e09c9d
  | 6, 6 => 0x2fc432f8631006b13cbd2f0bb2e8b92e07f2dc432d8b52d099198b20b4b32c8b11b4b0230af2b82d
  | 6, 7 => 0xfccb1b06302043328c3210c911cc81bcc73186b0c87f0f8c515444034262ac37310b330cc2304c0
  | 6, 8 => 0x368d9228d81fc271000d120d72e8d6354d40cc321f4d33480d3443c0ecd011c7533cce2accd330c5
  | 6, 9 => 0x9c683940d154c53904430c5d18c8c38ce238464380df164de2b4810ec6c0703237427208dc318db
  | 6, 10 => 0x3d0273ccc13c8823c4f0164a638c4d118771648e18cef3b8ed31cec20c3f3acea3a4e839ce629491
  | 6, 11 => 0x148fc2a80d190323eceb0d4fa09c273e441334f8198ab22cca208083dc6a3d88e1c4b509cf53580d
  | 6, 12 => 0x2fcb30c83b190a42cc6c0fd02231010e4c6400b21fcff190fe3f88f3f48f288c5314b13d43e1d82d
  | 6, 13 => 0x430353f90b1b46b4290942035175071886f3b4bf0b4632b45f31506124c13d06b1e4c630d0541103
  | 6, 14 => 0xf9143c8c5110ba0d0551f0a544cd916c4f0fcd6099122d9111cc304405843c080b4844382d4348c
  | 6, 15 => 0x34ad4689718cb50b519151180704f29c8c36c3b0ec48190841d10537d17164a9174834588445449
  | 6, 16 => 0x1fc3437cbd484622acb64807f1b0b42291f2645f2ac3f2ac8f0c8c64786b474c74141c4706546c82
  | 6, 17 => 0x18cab1640d4a4472c52849c1c0347b49834070a6229251a09f490c71ad232ac550d43f4890624491
  | 6, 18 => 0x2e1364bd351fcc64d1334c81c2c4c54c5303041c4bc0d4b8760212d4b00d0c8644145906d2b4a912
  | 6, 19 => 0x4850a4f0584ed161e01c0c8c517d3a0fd304e5381ec274dcc40b4ee020c60e408155350f86b1bc6f
  | 6, 20 => 0x5048a02027460301181c0343f0f05d1fc92358085013f4853e1600d0fc404d91a0b4321913d2ac84
  | 6, 21 => 0x34a51fcc71ec40515431494426c0d50c5d5081c0344409c1c42c642948216cb60c9070703e1008a
  | 6, 22 => 0x415482082d164ed2986251c321bced3008231c591ac5f2dc552e8bb1fc080c8bf021163f83f518c6
  | 6, 23 => 0x9c3f1d8663f8340fcda1e4551043052c7f09c66528ab164d1210341cc8b2ad411542d165490713e
  | 6, 24 => 0x25c0d549051902d30cc5034432084f154c35441c034525414f1bc785380d45097534275304018c6b
  | 6, 25 => 0x42d430c8630cd070708231c8f5540817486239540206f034811dc83460630d87a034ab1203054c84
  | 6, 26 => 0xfc1c18c483188f18cab459561fc790b42d2b06b494590f83f1b51c0c8272286b164544843e07040
  | 6, 27 => 0x22c3530509504550d0b12089f310524295c20d5b53034414c7228ed03520034ba569595606355c08
  | 6, 28 => 0x3f83f1aca92d83418d600dc4d104a00fc2753082154640d0320c15f578a6148e80d55d150c90fc0d
  | 6, 29 => 0xf830034401600858c0d1bc8a2ac0853040450b11bc830340d1f162584c1208320c9300f8081847f
  | 6, 30 => 0x20c4020c0d070271fc1c18c344502d34c0d18c0d1f0f82a967070300d1001fcc12ad6642d6559027
  | 6, 31 => 0x21252114323c2d070ad5b4c55b027518c3359031900d164c725d6b1916a09c350c9695a06445c0d
  | 6, 32 => 0x1bc225cd724d8595c4a35c07f0c80d1fc30250ab0f50a0d0bd19c79480c72d16f5b8843594c09ca5
  | 6, 33 => 0x5d9692ac782c42d4d94c0c063165493181c2280d15575148585d1181ac83034d82ac08320d611cef
  | 6, 34 => 0x34401202718c63218890e1792d4ab315784c88a09d0941040034351004d5dcd60f97509c7f1002d
  | 6, 35 => 0xc80d20cc64c9480b43218d7b2e8795894c31c5930532510c53b4595e866380630c0405302d2ac7f
  | 6, 36 => 0x2bc6b5f97d47c3e18cab1fc0d09d061fcb650c1c5f0c550808034c11e06618c7c0f88a1200d228aa
  | 6, 37 => 0x154b21486d
  | 7, 0 => 0x635880c981630a01b08a62d2162989620c120587618320b5856118460d8242c32604276006f28d7f
  | 7, 1 => 0x10d810b430664496619720d9609d9525d41650641b59364875645041b53c6418f63948578322cd88
  | 7, 2 => 0x6887d2fc74685a0610b51919f6799d6759c3598e1986466d8619d8261483318810f06753187668c1
  | 7, 3 => 0x1f0c168d0766daa669a9631a80e5820c9a76990d631a5681a4459884106b3f5a309c9822d440b541
  | 7, 4 => 0x3059909dad3b8590b482638ee621950b5ac3590b305973783d09c436817d60432299a0358926ad84
  | 7, 5 => 0x6d80d6d5b4411b33f8273b58e6643f0c58b1adb26c48f668630f09e1d0811e5b00fdaf644416b88b
  | 7, 6 => 0x711c362d31708d6609c1701a6605bf6f97f6f5830c9bc0c827681bb205ba09d866e5b86d1b72e82d
  | 7, 7 => 0xc864359bd294b11482d2248b0350309d83411a05054a6e4326051631dc542c8366c43630c168c32
  | 7, 8 => 0x37d8120c0d10c3b4119b0c8832298e724ab205c81558b09d920c9066f5b2190c171c4d10d5e71830
  | 7, 9 => 0x6f0a065427610275fda0741a030c2d1fc4173c81359ce411997340d10c3b731c772db47283261864
  | 7, 10 => 0x751c674dd262cc10c864175820c9866045d358a9305cb621885fd866fd96744fe09c646b4c51c4c9
  | 7, 11 => 0x480320c808760d6609c76fd14645c572c27189841bd8775c32428d61f18162daa7585f7553272432
  | 7, 12 => 0x6f5b9664430c90417427484271d88c62d7f09c2d759846042709d9b6f1a0369d91b544239b36698d
  | 7, 13 => 0x20c59631c66ed4c2dddb6f1d16b4c7358c176827359a741104204db414c11910430582204ee2a427
  | 7, 14 => 0x23dc668c493b85b199c760d0477c277783210db3358640c99d6a8643b47f775dc0c9990c83e4047f
  | 7, 15 => 0x9d31714c115514619810b4836a0342cd8c620274c0521f1c96542d0b5513e827649a30c90410d9a
  | 7, 16 => 0x61d01631e16a83f0d188690ee2adc9190c60c840405441242d2b43209c2d781aa61427610b1680d6
  | 7, 17 => 0x9d88680430b592305882042721067224c1205a0359e4610d6668c178cba0b5e27598e10dc066d7f
  | 7, 18 => 0x7adea0b45f669e97a04325de74186a665886098665c27230a46318660d81111e63587b621922a9e5
  | 7, 19 => 0x655ee26c32428812dcc14c879645ed09db67b0621983213d0162d9b09d81605b363d7f680321c483
  | 7, 20 => 0x6102d1907f6e5f131c0d1b17f725a162da0605f066da06742d6207f0c827299aa494897bd81630c1
  | 7, 21 => 0x1542709d860c9db7d1360c863631884102d7cd810c9f21487509cc16d0320c8c1100d62b480304c7
  | 7, 22 => 0x6c0325b0667dc836819609c6d6d084405f645027411a76598a3b98b09d8c0343220c8168032781f5
  | 7, 23 => 0x1fc6409cb1125800ec320342775520209f9681a07dd820c9cc71827604c1298d620c27631f809d83
  | 7, 24 => 0x638c110c497e90126d82175c675832429993593c35889605070d8326e57f0b42774c830c8de7dc89
  | 7, 25 => 0xe5eb358d6411b90c8d660d820c9fb020641c46b6fd216389f605011bd0109d9810c646450b2d5f7
  | 7, 26 => 0x6f4376a8830edbc09dcb724270c99d189cb405c56c8273043b191fd28dd60c94a6048a19181205fc
  | 7, 27 => 0x6f4780c9aa6d5b918dd10c843725bd30514724b913464714274598e601091f183755eb3588f09dcc
  | 7, 28 => 0x630277208a3b8f4611360c9846fc270b5c8404321904368c817f8822902716443304640c8ee63104
  | 7, 29 => 0x25c27304641002709c8a0b58b7fd0420c39680c16817f0b5887590109d016f5883b5a00b4b560de2
  | 7, 30 => 0x20c4d20d7f5ad8b6e88b631ab7199a50443228d620d686f4810c999416018008309c32324580ec30
  | 7, 31 => 0x20c6309da7358644848310c2d681c841188411b9680d6406037c0c136e02619843783209d7f63037
  | 7, 32 => 0xd02d411d03f8ba1c1bc0b6063f9970c8320c9d0814d61918c6499a09c34305ab40604104a009d30
  | 7, 33 => 0x824336d90410d78190430c02731cd630427404d6820813b988680436a883744c181c0d6b6025fd8c
  | 7, 34 => 0x204c12059b305884120c3a9e20ca0b61832035d068043755f94188961991630270ca0a60d8b20503
  | 7, 35 => 0x638ed315a36802710cc1205b9304946808e0f02760c3266443174aa30dc50c8370c8320c8ed60db4
  | 7, 36 => 0x6087422d6574c2762c3210c08505847186366c73165c43ba0e104660c86f305bc3582d5c18683588
  | 7, 37 => 0x5fca53f60f09c276f4270c988631206318309c32450d6610c12043f190596210466d0b09c431f083
  | 7, 38 => 0xd4432a9c91b61117483204390c8813f8a6665ad426104107f10c4f0c8c1304db1605d191a668185
  | 7, 39 => 0x10dc76e4645f42d605cb174640b4c15fc321646b20c6425c2d0b4c1524c609c32600ee848822d5c7
  | 7, 40 => 0xcc660b5a320586854396097f19214611a7291a01298b2e8c109c36618811340d305993582719a13
  | 7, 41 => 0x1fd9b27c8931d9b60c832c48220dd36398b6c49b528ad0c9e561c790fdea1fc273058851d880c9a7
  | 7, 42 => 0x2d58e164897cc832059b339867244320104715831fc271b427745a76f47f85c812ad836303285999
  | 7, 43 => 0x3143232439100642e4ab204365fc2d6458b09cee4518060c43191ad24c39191e27e07c6007469db9
  | 7, 44 => 0x8682762188190d61a82d3b98b63a1961218410326ae152ac323f9c820c83680813584f304714c996
  | 7, 45 => 0x681aa4198810d8c108270b5860fcc12059909cc1358c1754973819962d831c0ee6802d86c2722427
  | 7, 46 => 0xc9ad4142720cc51650442a1f3058878840878c3304a66386409dbf5fdba611a0874322f0d60b61c
  | 7, 47 => 0x754640c84342dcb250430c82709d830c82d41cd61920f1903263835884d62aa201d18c20d962b427
  | 7, 48 => 0x3598331d0c304ee0ca222dc3210c640c9a70b46d6e45845066648836219168083485c40cda03580d
  | 7, 49 => 0x110f720d864f20f0b516205843b9811ac34730276f19b1a9011e44d158270e4b171cc12041c09d9b
  | 7, 50 => 0x620275fda062c3209dbd0c8322298c8887f09d9988c3250c43754272102768027620db725423b901
  | 7, 51 => 0x358555fd8862dba0c82709d380c1841920a6302d69184510276fc2d3b583895c60b57f0da240c97d
  | 7, 52 => 0x74c6c6988140599601860b5d509cd60b4d66fcee4110409d043042d18e260c98820cec3059b68030
  | 7, 53 => 0x6184e3042d6e59d1044b3b97f620646aceb10cee0b5bf3582d7e08a070d63b58437cc16d9ab09c64
  | 7, 54 => 0xc9867554c3058c755bf7245510da0620325fdab620c1894520218c8a0c1359a5611b989d835fc2d
  | 7, 55 => 0x164c16b4aa324c120cc6761a70b58e0c88109c643062a605b919229605e2871e6681216d032609d6
  | 7, 56 => 0x21f80b5841dc838b04a620ee8086f09da761066410ee204825fdc61a4744057f620a60ca2b09d7f
  | 7, 57 => 0x6b4273b8278b57f1754a730d6451c630c7c1e48309c276e5890c85b1658b620d60c8c13b8ee66c64
  | 7, 58 => 0x531c72699941182645cc8c1bd09e2f3058b6398436827608ab36d8c8086d8b8c14143209cb121c83
  | 7, 59 => 0x60c324c8c71e63309cc78c9a709c4020cc16a42720e311c4810fc9710c8e681813598e3b88360436
  | 7, 60 => 0x8d06d09cad20d881918609c7f0b5c60c9881760a1ac3410c830b5a063c326108109ce50ccee1fc35
  | 7, 61 => 0x6d0c16ac3266d82034435fc32309043054c100326057f62c642ea361fdeb205c768e250c88530635
  | 7, 62 => 0x610c1208c309d7f6806471c7f83dab6d0c13058c09d013b5a56f0c609db90c8270b59262de6305b9
  | 7, 63 => 0x9c641f027631ab034aa6548317cd662da71b63835a370c83260d9b621880c843314c109da00b443
  | 7, 64 => 0x2a981404326806409dc90c9ea09d922ac271e03220c273b982619c73598109cb1451a0639a618864
  | 7, 65 => 0x4c9a01918c198d625d8c4806409cd6305a0618323048a2ad7f6659c631aa6e4c1190320b4c511092
  | 7, 66 => 0x72c8123a021b02d1fc27358320c9cb3063b76d8b89da71bc436ce3a40e39601c50c8582042d10c43
  | 7, 67 => 0x20d040d0ee71c276102d158c10c8836f02710cc116e0f09d866197f0c98020c4309cdf09c433b8ee
  | 7, 68 => 0x3047f09cd620c6f0c827358836d883638c68283209dbf20c8f680ee358432048109cc109e000c900
  | 7, 69 => 0x6318e070ee484c11bcc609c2d42c3069c83358ee6f00d72c8a0c1ab41c830b5bc034810208a41040
  | 7, 70 => 0x359096802716483630636f0ab205de2046320c3268da06f5a771d040ca3c09d800204309d866d8d6
  | 7, 71 => 0x1fc2709c2d09d8c31c3260d9909e3d0c8ba20c2d20427020d60c8c1619841fd880d4816808f09d16
  | 7, 72 => 0xb5a020da409c27618c1410596a5a031d866f4273b98c305f920da0100c130427680d618c2720dc7
  | 7, 73 => 0x35843165c6621200b432755a020d867946b035a06a4322d4c36818613cc172cd67dc636304320c63
  | 7, 74 => 0xb4c16f02d3185b0c8343b8275fdc860432304810b43220dc71fde5190620c0c183d803045f5323e
  | 7, 75 => 0xc9cc708d60358c09c277317f6802d1fcc768181304816f1cb2e9c609c580c98c5fdc51987f09c2d
  | 7, 76 => 0x405a08fcc420c273583209de56b5f3358271e584680d66300d72c63191860c8324100d09c5820463
  | 7, 77 => 0x205a020cd60c9cb0c17f4040d0c9c6304270b42730481680c15fcd65fd445fd860c8c1718c16f08f
  | 7, 78 => 0x41c59715a03581c69c323058c314c309c8a09db9
  | 8, 0 => 0x6210420d8666832610640c86483c64680d60b4646f19920da2630430b4430b5e2191eb09e407142d
  | 8, 1 => 0xb4430b5cc7a9ab68227190646310410e0a605011918530481359825fc2d09de06b5a220d8310c83
  | 8, 2 => 0x10d968899920da609c83625c67118a1902709cee789a36382769c32191b410c4360dd5604836e5d6
  | 8, 3 => 0x405838082d20c2d410640b48361c8309d97675d02248371881671bf7442d19032809bd10c830b464
  | 8, 4 => 0x72c2d6a9880b5b110d846702766dab7ccd60b43961883191960b4436b5b33b8c120c437262220464
  | 8, 5 => 0x1902d61c32190c1648640c99d20d7f20c640b4640b42d10c64714430b42d3b82d689bd0b46409dc4
  | 8, 6 => 0x3b9a00b4c1204837897f62c2d6f0646684320c3220d880b5a2191a0610d672c4360dc963027191e0
  | 8, 7 => 0x20c2762027410830b5c620c6462464191a019064631d0359a76d02720d8e8002d0b42d7a99973043
  | 8, 8 => 0x9c2d6b58a3ba0f191d01904309c278084320c2d20d820c88320d927ad835fdbc83cc1205d06b443
  | 8, 9 => 0x61c2769a02190272042d1902d6e4640b432754640c98620c4320c2d828436210409c64610833b827
  | 8, 10 => 0x190322248320dc5191bd0c983190c11918c5fdc4621846f1d10b5a009d8c0c8277808310c320b583
  | 8, 11 => 0x6684336c830c82d358270c8643048166c270b57f6c4649002d09c8372d923b98b20d9720c270b42d
  | 8, 12 => 0x1908383c2d09c270c8436b4277142d1908365864191a03582d6acc1620644118c611a70b42d64987
  | 8, 13 => 0x744640c88320dcb20dd56e5c6745e280843889cc0c8ee828270c9b409c2d0b588410430c8436102d
  | 8, 14 => 0x10cc171a0066dd50b4836188320d040b5a020c2d680d660d8c60c2d6803209c8363032411890c82d
  | 8, 15 => 0xb4831902761883714816acd6620836102d0b5ab3b8270ca270b4430b4830b464190ee7308f0b582
  | 8, 16 => 0xb48320c2720c830b58369c3220c2d62d046304309cc1204275fc2720c2d20c3235a0a789bc20c2d
  | 8, 17 => 0xb42d6202d72d840b42d09db46802d63043358ee5fc8309de009cc10b4275fdc60b42d10c8319064
  | 8, 18 => 0x2d
  | 9, 0 => 0x2d20c2d190831902d1902d1908319043
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_45 roots_45 6 s ws hint
  | 1 => checkCutEntry dom_31 roots_31 8 s ws hint
  | 2 => checkCutEntry dom_62 roots_62 8 s ws hint
  | 3 => checkCutEntry dom_59 roots_59 8 s ws hint
  | 4 => checkCutEntry dom_61 roots_61 8 s ws hint
  | 5 => checkCutEntry dom_47 roots_47 7 s ws hint
  | 6 => checkCutEntry dom_57 roots_57 6 s ws hint
  | 7 => checkCutEntry dom_29 roots_29 5 s ws hint
  | 8 => checkCutEntry dom_27 roots_27 5 s ws hint
  | 9 => checkCutEntry dom_58 roots_58 5 s ws hint
  | 10 => checkCutEntry dom_60 roots_60 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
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
private theorem z6_464 : ∀ i, 464 ≤ i → i < 472 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 464 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 472 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split (range_split z6_112 z6_128) (range_split z6_144 z6_160)) (range_split (range_split z6_176 z6_192) (range_split z6_208 z6_224)))) (range_split (range_split (range_split z6_240 (range_split z6_256 z6_272)) (range_split (range_split z6_288 z6_304) (range_split z6_320 z6_336))) (range_split (range_split (range_split z6_352 z6_368) (range_split z6_384 z6_400)) (range_split (range_split z6_416 z6_432) (range_split z6_448 z6_464)))))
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
private theorem z7_976 : ∀ i, 976 ≤ i → i < 986 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 976 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 986 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split (range_split z7_112 z7_128) (range_split z7_144 z7_160)) (range_split (range_split z7_176 z7_192) (range_split z7_208 z7_224)))) (range_split (range_split (range_split (range_split z7_240 z7_256) (range_split z7_272 z7_288)) (range_split (range_split z7_304 z7_320) (range_split z7_336 z7_352))) (range_split (range_split (range_split z7_368 z7_384) (range_split z7_400 z7_416)) (range_split (range_split z7_432 z7_448) (range_split z7_464 z7_480))))) (range_split (range_split (range_split (range_split z7_496 (range_split z7_512 z7_528)) (range_split (range_split z7_544 z7_560) (range_split z7_576 z7_592))) (range_split (range_split (range_split z7_608 z7_624) (range_split z7_640 z7_656)) (range_split (range_split z7_672 z7_688) (range_split z7_704 z7_720)))) (range_split (range_split (range_split (range_split z7_736 z7_752) (range_split z7_768 z7_784)) (range_split (range_split z7_800 z7_816) (range_split z7_832 z7_848))) (range_split (range_split (range_split z7_864 z7_880) (range_split z7_896 z7_912)) (range_split (range_split z7_928 z7_944) (range_split z7_960 z7_976))))))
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
private theorem z8_272 : ∀ i, 272 ≤ i → i < 283 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 11 272 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 283 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 (range_split z8_112 z8_128)))) (range_split (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)) (range_split (range_split z8_208 z8_224) (range_split z8_240 (range_split z8_256 z8_272)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 22 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 6 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 22 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 6 → Bool) : Bool := (12321548406663994620 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 0]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [5, 0]⟩, ⟨.and, [3, 4]⟩, ⟨.not, [7]⟩, ⟨.or, [2, 9]⟩, ⟨.not, [9]⟩, ⟨.and, [11, 10]⟩, ⟨.or, [8, 13]⟩, ⟨.and, [12, 1]⟩, ⟨.or, [14, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_128756__k11_aux

theorem PEqualNP.Outside.V_meta_128756__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12321548406663994620 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12321548406663994620 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128756__k11_aux.upper, PEqualNP.Outside.V_meta_128756__k11_aux.lower⟩
